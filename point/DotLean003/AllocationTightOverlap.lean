import DotLean003.AllocationCross
import DotLean003.AllocationCore
namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators
section
variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

theorem localDegree_split (B : I → Finset P) (A U : Finset I) (z : P) (hsub : U⊆A) :
    localDegree B (A\U) z + localDegree B U z = localDegree B A z := by
  unfold localDegree
  have he : (A\U).filter (fun i=>z∈B i) =
      (A.filter (fun i=>z∈B i))\(U.filter (fun i=>z∈B i)) := by
    ext i
    simp
    tauto
  have hs : U.filter (fun i=>z∈B i)⊆A.filter (fun i=>z∈B i) := by
    intro i hi
    exact mem_filter.mpr ⟨hsub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  rw [he,card_sdiff hs]
  exact Nat.sub_add_cancel (card_le_card hs)

/-- Degree of a point in a pair link is exactly the triple multiplicity. -/
theorem triple_degree_labelSet (B : I → Finset P) (x y z : P) :
    localDegree B (labelSet B {x,y}) z = (labelSet B {x,y,z}).card := by
  unfold localDegree
  congr 1
  ext i
  simp [labelSet,insert_subset_iff,and_assoc,and_left_comm,and_comm]

/-- Of the selected-set misses, precisely h or more are already on omitted
rows, because the selected point w itself is missing on every such row. -/
theorem retained_miss_bound (B : I→Finset P) (S : Finset P)
    (x y w : P) (hw : w∈S) (X h : ℝ)
    (hA : (((labelSet B {x,y})\((labelSet B {x,y})∩(labelSet B {x,w}))).card:ℝ)=h)
    (hmiss : ∑ i∈labelSet B {x,y},((S\B i).card:ℝ) ≤ X) :
    ∑ i∈(labelSet B {x,y})∩(labelSet B {x,w}),((S\B i).card:ℝ) ≤ X-h := by
  classical
  let C := labelSet B ({x,y}:Finset P)
  let R := labelSet B ({x,w}:Finset P)
  let U := C∩R
  let A := C\U
  have hcard : (A.card:ℝ)=h := hA
  have hwmiss : ∀ i∈A,w∉B i := by
    intro i hi hiw
    obtain ⟨hiC,hiU⟩ := mem_sdiff.mp hi
    have hix : x∈B i := (mem_filter.mp hiC).2 (by simp)
    have hiR : i∈R := mem_filter.mpr ⟨mem_univ _,by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption⟩
    exact hiU (mem_inter.mpr ⟨hiC,hiR⟩)
  have hAmin : (A.card:ℝ) ≤ ∑ i∈A,((S\B i).card:ℝ) := by
    calc
      _ = ∑ _i∈A,(1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hh : 0<(S\B i).card :=
          card_pos.mpr ⟨w,mem_sdiff.mpr ⟨hw,hwmiss i hi⟩⟩
        exact_mod_cast (show 1≤(S\B i).card by omega)
  have hsum : (∑ i∈A,((S\B i).card:ℝ))+(∑ i∈U,((S\B i).card:ℝ)) =
      ∑ i∈C,((S\B i).card:ℝ) :=
    sum_sdiff (show U⊆C from inter_subset_left)
  change (∑ i∈C,((S\B i).card:ℝ))≤X at hmiss
  change (∑ i∈U,((S\B i).card:ℝ))≤X-h
  linarith

/-- Actual cross-edge lower bound from two tight pair links. Every
moment and omission term is established from indexed incidence. -/
theorem tight_link_cross_bound (B : I → Finset P) (S : Finset P)
    (x y w : P) (q h X : ℝ) (m k : ℕ)
    (hm : (m:ℝ)=ell q) (hk : (k:ℝ)=block q)
    (hS : (S.card:ℝ)=ell q) (hv : (Fintype.card P:ℝ)=vol q)
    (hC : ((labelSet B {x,y}).card:ℝ)=rad q)
    (hR : ((labelSet B {x,w}).card:ℝ)=rad q)
    (hU : (((labelSet B {x,y})∩(labelSet B {x,w})).card:ℝ)=rad q-h)
    (hw : w∈S) (hx : x∈S)
    (hsize : ∀ i,(B i).card=k)
    (hmiss : ∑ i∈labelSet B {x,y},((S\B i).card:ℝ)≤X)
    (hminC : ∀ z∉S,m≤(labelSet B {x,y,z}).card)
    (hminR : ∀ z∉S,m≤(labelSet B {x,w,z}).card) :
    crossBound q h X ≤
      ∑ i∈(labelSet B {x,y})\((labelSet B {x,y})∩(labelSet B {x,w})),
      ∑ j∈(labelSet B {x,w})\((labelSet B {x,y})∩(labelSet B {x,w})),
      (((B i∩B j).card:ℝ)-rad q) := by
  classical
  let C := labelSet B ({x,y}:Finset P)
  let R := labelSet B ({x,w}:Finset P)
  let U := C∩R
  let A := C\U
  let J := R\U
  have hUSC : U⊆C := inter_subset_left
  have hUSR : U⊆R := inter_subset_right
  have hcardA : (A.card:ℝ)=h := by
    unfold A
    rw [card_sdiff hUSC,Nat.cast_sub (card_le_card hUSC)]
    change (C.card:ℝ)=rad q at hC
    change (U.card:ℝ)=rad q-h at hU
    linarith
  have hcardJ : (J.card:ℝ)=h := by
    unfold J
    rw [card_sdiff hUSR,Nat.cast_sub (card_le_card hUSR)]
    change (R.card:ℝ)=rad q at hR
    change (U.card:ℝ)=rad q-h at hU
    linarith
  have hmissU := retained_miss_bound B S x y w hw X h hcardA hmiss
  have hAmin : ∀ z∉S,m≤localDegree B A z+localDegree B U z := by
    intro z hz
    change m≤localDegree B (C\U) z+localDegree B U z
    rw [localDegree_split B C U z hUSC]
    change m≤localDegree B (labelSet B {x,y}) z
    rw [triple_degree_labelSet]
    exact hminC z hz
  have hJmin : ∀ z∉S,m≤localDegree B J z+localDegree B U z := by
    intro z hz
    change m≤localDegree B (R\U) z+localDegree B U z
    rw [localDegree_split B R U z hUSR]
    change m≤localDegree B (labelSet B {x,w}) z
    rw [triple_degree_labelSet]
    exact hminR z hz
  have hxA : ∀ i∈A,x∈B i := by
    intro i hi
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2 (by simp)
  have hxJ : ∀ i∈J,x∈B i := by
    intro i hi
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2 (by simp)
  exact cross_bound_from_incidence B A J U S x q h X m k
    ⟨hcardA,hcardJ,hU⟩ ⟨hS,hv⟩ hm hk (fun i _=>hsize i) hmissU
    hx hxA hxJ hAmin hJmin

/-- A cross edge with h=1 is just one term; the signed spectral bound
contradicts the actual cross count. -/
theorem no_tight_single_overlap (B : I→Finset P) (A J : Finset I)
    (q X : ℝ) (hq : 4≤q) (hX : X≤2)
    (hA : A.card=1) (hJ : J.card=1)
    (hcross : crossBound q 1 X≤∑ i∈A,∑ j∈J,(((B i∩B j).card:ℝ)-rad q))
    (hspec : ∀ i∈A,∀ j∈J,(((B i∩B j).card:ℝ)-rad q)≤rad q) : False := by
  have hsum : (∑ i∈A,∑ j∈J,(((B i∩B j).card:ℝ)-rad q)) ≤
      ∑ _i∈A,∑ _j∈J,rad q := by
    apply sum_le_sum
    intro i hi
    exact sum_le_sum (hspec i hi)
  have hr : (∑ _i∈A,∑ _j∈J,rad q) = rad q := by
    simp only [sum_const,hA,hJ,one_nsmul]
  rw [hr] at hsum
  exact (not_le_of_gt (cross_one_impossible hq hX)) (hcross.trans hsum)
end

#print axioms retained_miss_bound
#print axioms tight_link_cross_bound
#print axioms no_tight_single_overlap
end
end DotLean003.Allocation
