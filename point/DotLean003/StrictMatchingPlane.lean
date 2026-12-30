import DotLean003.StrictMatchingRigidity
import DotLean002.Types

open Finset
open scoped BigOperators
namespace DotLean003.Strict
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]

theorem intersection_degree_sum (E : Finset (Finset PLabel)) (A : Finset PLabel) :
    (∑ B∈E,(A∩B).card) = ∑ v∈A,supportDegree E v := by
  have hl (B : Finset PLabel) : (A∩B).card =
      ∑ v∈A, if v∈B then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hf : A.filter (fun v => v∈B) = A∩B := by ext v; simp
    rw [hf]
    simp
  simp_rw [hl]
  rw [sum_comm]
  unfold supportDegree
  apply sum_congr rfl
  intro v hv
  rw [←sum_filter]
  simp

theorem linear_plane_intersections (q : ℕ) (E : Finset (Finset PLabel))
    (hE : E.card=q^2+q+1) (hsize : ∀ A∈E,A.card=q+1) (hdeg : ∀ v,supportDegree E v=q+1)
    (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (A B : Finset PLabel) (hA : A∈E) (hB : B∈E) (hab : A≠B) :
    (A∩B).card=1 := by
  have hs := intersection_degree_sum E A
  have hsum' : (∑ X∈E,(A∩X).card) = (q+1)*(q+1) := by
    simpa [hdeg,hsize A hA] using hs
  have har : (q+1)*(q+1)=(q^2+q)+(q+1) := by ring
  have hsum : (∑ X∈E.erase A,(A∩X).card)=q^2+q := by
    have h := sum_erase_add E (fun X => (A∩X).card) hA
    simp only [inter_self,hsize A hA,hsum',har] at h
    omega
  have hcard : (E.erase A).card=q^2+q := by rw [card_erase_of_mem hA,hE]; omega
  have hmin : ∀ X∈E.erase A,1≤(A∩X).card := by
    intro X hX
    exact card_pos.mpr (hmeet A hA X (mem_erase.mp hX).2)
  have hBe : B∈E.erase A := mem_erase.mpr ⟨Ne.symm hab,hB⟩
  have hBmin := hmin B hBe
  by_contra hnot
  have hlt : 1<(A∩B).card := by omega
  have htot : (∑ X∈E.erase A,(1:Nat)) < ∑ X∈E.erase A,(A∩X).card :=
    sum_lt_sum hmin ⟨B,hBe,hlt⟩
  simp [hcard,hsum] at htot

theorem pair_in_one_line (q : ℕ) (E : Finset (Finset PLabel))
    (hlabels : Fintype.card PLabel=q^2+q+1)
    (hE : E.card=q^2+q+1) (hsize : ∀ A∈E,A.card=q+1)
    (hdeg : ∀ v,supportDegree E v=q+1)
    (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (x y : PLabel) (hxy : x≠y) :
    ∃! A : Finset PLabel, A∈E ∧ x∈A ∧ y∈A := by
  classical
  let D := E.filter (fun A => x∈A)
  have hD (A : Finset PLabel) (ha : A∈D) : A∈E ∧ x∈A := mem_filter.mp ha
  let W := D.biUnion (fun A => A.erase x)
  have hdisj : (↑D : Set (Finset PLabel)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hab
    simp only [Function.onFun,disjoint_left]
    intro z hzA hzB
    have hAz := mem_erase.mp hzA
    have hBz := mem_erase.mp hzB
    have hsub : ({x,z} : Finset PLabel) ⊆ A∩B := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
      exact ⟨⟨(hD A hA).2,(hD B hB).2⟩, ⟨hAz.2,hBz.2⟩⟩
    have hh := card_le_card hsub
    have hint := linear_plane_intersections q E hE hsize hdeg hmeet A B (hD A hA).1 (hD B hB).1 hab
    rw [hint] at hh
    simp [Ne.symm hAz.1] at hh
  have hsub : W ⊆ (univ : Finset PLabel).erase x := by
    intro z hz
    obtain ⟨A,hA,hza⟩ := mem_biUnion.mp hz
    exact mem_erase.mpr ⟨(mem_erase.mp hza).1,mem_univ _⟩
  have hDcard : D.card=q+1 := hdeg x
  have hWcard : W.card=q^2+q := by
    dsimp [W]
    rw [card_biUnion hdisj]
    have he (A : Finset PLabel) (ha : A∈D) : (A.erase x).card=q := by
      rw [card_erase_of_mem (hD A ha).2,hsize A (hD A ha).1]
      omega
    rw [sum_congr rfl he]
    simp [hDcard]
    <;> ring
  have hUcard : ((univ : Finset PLabel).erase x).card=q^2+q := by
    rw [card_erase_of_mem (mem_univ x),card_univ,hlabels]
    omega
  have hEq : W = (univ : Finset PLabel).erase x :=
    eq_of_subset_of_card_le hsub (by rw [hWcard,hUcard])
  have hY : y∈W := by rw [hEq]; simp [Ne.symm hxy]
  obtain ⟨A,hA,hya⟩ := mem_biUnion.mp hY
  have hAx := hD A hA
  have hAy := (mem_erase.mp hya).2
  refine ⟨A,⟨hAx.1,hAx.2,hAy⟩,?_⟩
  intro B hB
  by_contra hne
  have hh := linear_plane_intersections q E hE hsize hdeg hmeet B A hB.1 hAx.1 hne
  have hsub : ({x,y} : Finset PLabel) ⊆ B∩A := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
    exact ⟨⟨hB.2.1,hAx.2⟩,⟨hB.2.2,hAy⟩⟩
  have hc := card_le_card hsub
  rw [hh] at hc
  simp [hxy] at hc

-- A blocking set of size q+1 in the recovered plane must itself be a line.
-- The proof uses pencil counting, without coordinatizing the plane.
theorem blocking_set_is_line (q : ℕ) (hq : 1≤q)
    (E : Finset (Finset PLabel))
    (hlabels : Fintype.card PLabel=q^2+q+1)
    (hE : E.card=q^2+q+1) (hsize : ∀ A∈E,A.card=q+1)
    (hdeg : ∀ v,supportDegree E v=q+1)
    (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (S : Finset PLabel) (hs : S.card=q+1) (hS : ∀ A∈E,(S∩A).Nonempty) :
    S∈E := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
  let T := E.filter (fun A => x∈A)
  let U := E\T
  have hTcard : T.card=q+1 := hdeg x
  have hUcard : U.card=q^2 := by
    dsimp [U]
    rw [card_sdiff (filter_subset _ _),hE,hTcard]
    omega
  have hUdeg0 : supportDegree U x=0 := by
    unfold supportDegree
    apply card_eq_zero.mpr
    ext A
    constructor
    · intro ha
      have hu := mem_sdiff.mp (mem_filter.mp ha).1
      exact False.elim (hu.2 (mem_filter.mpr ⟨hu.1,(mem_filter.mp ha).2⟩))
    · simp
  have hUdeg (z : PLabel) (hz : z≠x) : supportDegree U z=q := by
    obtain ⟨L,hL,hunique⟩ := pair_in_one_line q E hlabels hE hsize hdeg hmeet x z (Ne.symm hz)
    have he : U.filter (fun A => z∈A) = (E.filter (fun A => z∈A)).erase L := by
      ext A
      simp only [mem_filter,mem_erase,mem_sdiff,U,T]
      constructor
      · rintro ⟨⟨ha,hnot⟩,hzA⟩
        refine ⟨?_,ha,hzA⟩
        intro heq
        subst A
        exact hnot ⟨hL.1,hL.2.1⟩
      · rintro ⟨hne,ha,hzA⟩
        refine ⟨⟨ha,?_⟩,hzA⟩
        intro hh
        exact hne (hunique A ⟨ha,hh.2,hzA⟩)
    unfold supportDegree
    rw [he,card_erase_of_mem (mem_filter.mpr ⟨hL.1,hL.2.2⟩)]
    change supportDegree E z - 1 = q
    rw [hdeg z]
    omega
  have hsum : (∑ B∈U,(S∩B).card)=q^2 := by
    rw [intersection_degree_sum]
    have he := sum_erase_add S (supportDegree U) hx
    rw [hUdeg0,add_zero] at he
    rw [←he]
    have hterms (z : PLabel) (hz : z∈S.erase x) : supportDegree U z=q :=
      hUdeg z (mem_erase.mp hz).1
    rw [sum_congr rfl hterms]
    simp [card_erase_of_mem hx,hs,pow_two]
  have hOne (B : Finset PLabel) (hB : B∈U) : (S∩B).card=1 := by
    have hm (C : Finset PLabel) (hC : C∈U) : 1 ≤ (S∩C).card :=
      card_pos.mpr (hS C (mem_sdiff.mp hC).1)
    by_contra! hn
    have hlt : 1<(S∩B).card := by have := hm B hB; omega
    have hh := sum_lt_sum hm ⟨B,hB,hlt⟩
    simp [hUcard,hsum] at hh
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(S.erase x).card by rw [card_erase_of_mem hx,hs]; omega)
  have hyx : y≠x := (mem_erase.mp hy).1
  have hyS : y∈S := (mem_erase.mp hy).2
  obtain ⟨A,hA,hunique⟩ := pair_in_one_line q E hlabels hE hsize hdeg hmeet x y (Ne.symm hyx)
  have hsub : S⊆A := by
    intro z hzS
    by_cases hzx : z=x
    · simpa [hzx] using hA.2.1
    by_cases hzy : z=y
    · simpa [hzy] using hA.2.2
    obtain ⟨B,hB,huniqueB⟩ := pair_in_one_line q E hlabels hE hsize hdeg hmeet y z (Ne.symm hzy)
    have hxB : x∈B := by
      by_contra hh
      have hBU : B∈U := mem_sdiff.mpr ⟨hB.1,by simp [T,hh]⟩
      have hsub2 : ({y,z} : Finset PLabel) ⊆ S∩B := by
        simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
        exact ⟨⟨hyS,hB.2.1⟩,⟨hzS,hB.2.2⟩⟩
      have hc := card_le_card hsub2
      rw [hOne B hBU] at hc
      simp [Ne.symm hzy] at hc
    have heq : B=A := hunique B ⟨hB.1,hxB,hB.2.1⟩
    exact heq ▸ hB.2.2
  have heq := eq_of_subset_of_card_le hsub (by rw [hs,hsize A hA.1])
  exact heq.symm ▸ hA.1

theorem strict_matching_plane (q : ℕ) (hq : 1≤q)
    (E : Finset (Finset PLabel)) (w₀ : Finset PLabel→ℝ)
    (hlabels : Fintype.card PLabel=q^2+q+1)
    (hsize : ∀ A∈E,A.card=q+1) (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (hw₀ : ∀ A∈E,0≤w₀ A) (hl₀ : ∀ v,load E w₀ v≤1)
    (hW₀ : (q:ℝ)<∑ A∈E,w₀ A) :
    ∃ plane : DotLean002.Plane q PLabel, plane.lines=E := by
  obtain ⟨S,hSE,w,hw,hl,hW,hactive⟩ := extremal_fractional_support E w₀
    (fun A hA => by rw [hsize A hA]; omega) hw₀ hl₀ q hW₀
  have hs (A : Finset PLabel) (hA : A∈S) := hsize A (hSE hA)
  have hm (A : Finset PLabel) (hA : A∈S) (B : Finset PLabel) (hB : B∈S) := hmeet A (hSE hA) B (hSE hB)
  obtain ⟨hScard,hdegree⟩ := fractional_support_rigid q S w hlabels hs hm hw hl hW hactive
  have hES : E⊆S := by
    intro A hA
    exact blocking_set_is_line q hq S hlabels hScard hs hdegree hm A (hsize A hA)
      (fun B hB => hmeet A hA B (hSE hB))
  have heq : S=E := Subset.antisymm hSE hES
  refine ⟨{
    lines:=S
    point_card:=by simpa [DotLean002.planeSize,pow_two] using hlabels
    line_card:=by simpa [DotLean002.planeSize,pow_two] using hScard
    size:=hs
    meet:=fun A hA B hB hAB => linear_plane_intersections q S hScard hs hdegree hm A B hA hB hAB
    join:=pair_in_one_line q S hlabels hScard hs hdegree hm
    degree:=hdegree },heq⟩

#print axioms strict_matching_plane
end DotLean003.Strict
