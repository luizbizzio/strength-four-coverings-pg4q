import DotLean003.StrictMatchingTrim

open Finset
open scoped BigOperators
namespace DotLean003.Strict
set_option autoImplicit false
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]
variable {α : Type*} [DecidableEq α]

def missingDegree (S : Finset α) (sig : α→Finset PLabel) (v : PLabel) : ℕ :=
  (S.filter (fun z => v∉sig z)).card

def shortOccurrences (O : Finset α) (sig : α→Finset PLabel) (q : ℕ) : Finset α :=
  O.filter (fun z => (sig z).card=q+1)

theorem missingDegree_partition (S : Finset α) (sig : α→Finset PLabel) (v : PLabel) :
    occDegree S sig v + missingDegree S sig v = S.card := by
  let D := S.filter (fun a => v∈sig a)
  have he : S.filter (fun a => v∉sig a) = S\D := by
    ext a
    simp only [mem_filter,mem_sdiff,D]
    tauto
  unfold occDegree missingDegree
  change D.card + (S.filter (fun a => v∉sig a)).card = S.card
  rw [he,card_sdiff (filter_subset _ _)]
  have hd : D.card≤S.card := card_le_card (show D⊆S from filter_subset _ _)
  exact (Nat.add_comm D.card (S.card-D.card)).trans (Nat.sub_add_cancel hd)

theorem sum_missingDegree (S : Finset α) (sig : α→Finset PLabel) :
    (∑ v : PLabel,missingDegree S sig v) =
    ∑ a∈S,(Fintype.card PLabel-(sig a).card) := by
  have he (v : PLabel) : missingDegree S sig v =
      ∑ a∈S, if v∉sig a then (1:ℕ) else 0 := by
    rw [←sum_filter]
    simp [missingDegree]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [←sum_filter]
  have hf : (univ.filter (fun v : PLabel => v∉sig a)) = univ\sig a := by ext v; simp
  rw [hf]
  simp [card_sdiff (subset_univ (sig a))]

theorem occDegree_disjoint_bound {M S O : Finset α} (hMS : Disjoint M S)
    (hMO : M⊆O) (hSO : S⊆O) (sig : α→Finset PLabel) (v : PLabel) :
    occDegree M sig v + occDegree S sig v≤occDegree O sig v := by
  unfold occDegree
  have hd : Disjoint (M.filter (fun a => v∈sig a)) (S.filter (fun a => v∈sig a)) := by
    rw [disjoint_left] at hMS ⊢
    intro a ha hb
    exact hMS (mem_filter.mp ha).1 (mem_filter.mp hb).1
  rw [←card_union_of_disjoint hd]
  apply card_le_card
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact mem_filter.mpr ⟨hMO (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  · exact mem_filter.mpr ⟨hSO (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩

theorem shortOccurrences_card_lower (q X : ℕ) (O S : Finset α) (sig : α→Finset PLabel)
    (hSO : S⊆O) (hS : ∀ z∈S,q+1<(sig z).card)
    (hsize : ∀ z∈O,q+1≤(sig z).card)
    (htail : (∑ z∈O\S, ((sig z).card-(q+1)))≤q+1+X) :
    O.card ≤ (shortOccurrences O sig q).card+S.card+(q+1+X) := by
  classical
  let M := shortOccurrences O sig q
  let R := O\(M∪S)
  have hMO : M⊆O := filter_subset _ _
  have hd : Disjoint M S := by
    rw [disjoint_left]
    intro a ha hsa
    have hshort : (sig a).card=q+1 := (mem_filter.mp ha).2
    have hlong := hS a hsa
    omega
  have hsub : M∪S⊆O := union_subset hMO hSO
  have hRsub : R⊆O\S := by
    intro a ha
    obtain ⟨haO,hanot⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨haO,fun hsa => hanot (mem_union.mpr (Or.inr hsa))⟩
  have hm (z : α) (hz : z∈R) : 1≤(sig z).card-(q+1) := by
    obtain ⟨hzO,hznot⟩ := mem_sdiff.mp hz
    have hmin := hsize z hzO
    have hne : (sig z).card≠q+1 := by
      intro he
      exact hznot (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hzO,he⟩)))
    omega
  have hRbound : R.card≤q+1+X := by
    calc
      R.card = ∑ z∈R,(1:ℕ) := by simp
      _ ≤ ∑ z∈R,((sig z).card-(q+1)) := sum_le_sum hm
      _ ≤ ∑ z∈O\S,((sig z).card-(q+1)) :=
        sum_le_sum_of_subset_of_nonneg hRsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ q+1+X := htail
  have hRc : R.card=O.card-(M.card+S.card) := by
    dsimp [R]
    rw [card_sdiff hsub,card_union_of_disjoint hd]
  have hUnionBound := card_le_card hsub
  rw [card_union_of_disjoint hd] at hUnionBound
  change O.card≤M.card+S.card+(q+1+X)
  omega

-- The actual trimming input is derived, not assumed: every selected omission accounts
-- for at most one unit of initial overloaded short-signature degree.
theorem selected_overload_bound (q K X : ℕ) (O S : Finset α) (sig : α→Finset PLabel)
    (hSO : S⊆O) (hS : ∀ z∈S,q+1<(sig z).card) (hScard : S.card=q-1)
    (hOdeg : ∀ v,occDegree O sig v=K-2)
    (hK : q+1≤K)
    (hX : (∑ z∈S,(Fintype.card PLabel-(sig z).card))≤X) :
    overload (shortOccurrences O sig q) sig (K-2-(q-1))≤X := by
  classical
  let M := shortOccurrences O sig q
  let b := K-2-(q-1)
  have hMO : M⊆O := filter_subset _ _
  have hd : Disjoint M S := by
    rw [disjoint_left]
    intro a ha hsa
    have hshort : (sig a).card=q+1 := (mem_filter.mp ha).2
    have hlong := hS a hsa
    omega
  have hbound (v : PLabel) : occDegree M sig v-b ≤ missingDegree S sig v := by
    have h := occDegree_disjoint_bound hd hMO hSO sig v
    rw [hOdeg] at h
    have hpart := missingDegree_partition S sig v
    dsimp [b]
    omega
  calc
    overload M sig b ≤ ∑ v : PLabel, missingDegree S sig v := sum_le_sum (fun v _ => hbound v)
    _ = ∑ z∈S,(Fintype.card PLabel-(sig z).card) := sum_missingDegree S sig
    _ ≤ X := hX

-- Full premise-to-plane bridge for Lemma 3.2: the caller supplies the
-- selected-long-signature concentration conclusion and the exact link incidence data.
-- No geometric or fractional-matching hypothesis remains.
theorem selected_signatures_recover_plane (q K X : ℕ) (hq : 4≤q)
    (O S : Finset α) (sig : α→Finset PLabel)
    (hlabels : Fintype.card PLabel=q^2+q+1)
    (hK : K=q*(q^2+q+1)+1)
    (hOcard : O.card=q*K-2)
    (hSO : S⊆O) (hScard : S.card=q-1)
    (hS : ∀ z∈S,q+1<(sig z).card)
    (hsize : ∀ z∈O,q+1≤(sig z).card)
    (hOdeg : ∀ v,occDegree O sig v=K-2)
    (htail : (∑ z∈O\S,((sig z).card-(q+1)))≤q+1+X)
    (hX : (∑ z∈S,(Fintype.card PLabel-(sig z).card))≤X)
    (hmargin : 2+2*X<q*(q-1))
    (hmeet : ∀ a∈O,∀ b∈O,a≠b → (sig a∩sig b).Nonempty) :
    ∃ plane : DotLean002.Plane q PLabel,
      plane.lines=(shortOccurrences O sig q).image sig ∧
      ∀ z∈O, ∀ L∈plane.lines,(sig z∩L).Nonempty := by
  classical
  let b := K-2-(q-1)
  let M := shortOccurrences O sig q
  have hmul := Nat.mul_le_mul_left q (show 3≤q^2+q+1 by omega)
  have hlarge : q+1<K := by omega
  have hb : 0<b := by dsimp [b]; omega
  have hbeq : b+(q-1)+2=K := by dsimp [b]; omega
  have hsurEq : q*b+q*(q-1)+q*2=q*K := by rw [←Nat.mul_add,←Nat.mul_add,hbeq]
  have hqK : 2≤q*K := by
    have h := Nat.mul_le_mul_left q (show 1≤K by omega)
    omega
  have hcount := shortOccurrences_card_lower q X O S sig hSO hS hsize htail
  change O.card≤M.card+S.card+(q+1+X) at hcount
  rw [hOcard,hScard] at hcount
  have hsur : q*b+X<M.card := by omega
  have hload : overload M sig b≤X := selected_overload_bound q K X O S sig hSO hS hScard hOdeg (by omega) hX
  obtain ⟨w,hw,hl,hW⟩ := trimmed_strict_weight q b X M sig hb hsur hload
  have hMO : M⊆O := filter_subset _ _
  have hsizeM (A : Finset PLabel) (ha : A∈M.image sig) : A.card=q+1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hz).2
  have hmeetO (a b : α) (ha : a∈O) (hb : b∈O) : (sig a∩sig b).Nonempty := by
    by_cases he : a=b
    · subst b
      rw [inter_self]
      exact card_pos.mp (by have := hsize a ha; omega)
    · exact hmeet a ha b hb he
  have hmeetM (A : Finset PLabel) (ha : A∈M.image sig) (C : Finset PLabel) (hc : C∈M.image sig) :
      (A∩C).Nonempty := by
    obtain ⟨a,haM,hAeq⟩ := mem_image.mp ha
    obtain ⟨c,hcM,hCeq⟩ := mem_image.mp hc
    rw [←hAeq,←hCeq]
    exact hmeetO a c (hMO haM) (hMO hcM)
  obtain ⟨plane,hplane⟩ := strict_matching_plane q (by omega) (M.image sig) w hlabels hsizeM hmeetM hw hl hW
  refine ⟨plane,hplane,?_⟩
  intro z hz L hL
  rw [hplane] at hL
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hL
  exact hmeetO z a hz (hMO ha)

#print axioms shortOccurrences_card_lower
#print axioms selected_overload_bound
#print axioms selected_signatures_recover_plane
end DotLean003.Strict
