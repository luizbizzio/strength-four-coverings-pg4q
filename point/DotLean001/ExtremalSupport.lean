import DotLean001.PerturbImprove
import DotLean001.PlaneFourSet
open Finset
open scoped BigOperators
namespace DotLean001

theorem extremal_fractional_support (E : Finset (Finset PLabel)) (w₀ : Finset PLabel→ℝ)
    (hcard : ∀ A∈E,A.card=4)
    (h₀ : ∀ A∈E,0≤w₀ A) (hl₀ : ∀ v,load E w₀ v≤1)
    (hW₀ : 3<∑ A∈E,w₀ A) :
    ∃ S⊆E, ∃ w : Finset PLabel→ℝ,
      (∀ A∈S,0<w A) ∧ (∀ v,load S w v≤1) ∧
      3<∑ A∈S,w A ∧ S.card≤(saturated S w).card := by
  classical
  let P : Nat→Prop := fun n =>
    ∃ w : Finset PLabel→ℝ, (∀ A∈E,0≤w A) ∧
      (∀ v,load E w v≤1) ∧ (∑ A∈E,w₀ A)≤(∑ A∈E,w A) ∧ activeScore E w=n
  have hP : ∃ n, P n := ⟨activeScore E w₀,w₀,h₀,hl₀,le_refl _,rfl⟩
  let m := Nat.find hP
  obtain ⟨w,hw,hl,hW,hm⟩ := Nat.find_spec hP
  let S := positiveSupport E w
  have hsmall : S.card≤(saturated E w).card := by
    by_contra! hbig
    obtain ⟨w',hw',hl',hW',hbetter⟩ := active_score_improves E w hcard hw hl hbig
    have hP' : P (activeScore E w') := ⟨w',hw',hl',hW.trans hW',rfl⟩
    have hmin := Nat.find_min' hP hP'
    change activeScore E w=m at hm
    rw [hm] at hbetter
    change m≤activeScore E w' at hmin
    omega
  have hload (v : PLabel) : load S w v=load E w v := support_load_eq E w hw v
  have hsaturated : saturated S w=saturated E w := by
    unfold saturated
    ext v
    simp [hload]
  refine ⟨S,positiveSupport_subset E w,w,?_,?_,?_,?_⟩
  · intro A hA; exact (mem_filter.mp hA).2
  · intro v; rw [hload]; exact hl v
  · rw [show (∑ A∈S,w A)=∑ A∈E,w A from support_weight_eq E w hw]
    exact lt_of_lt_of_le hW₀ hW
  · rwa [hsaturated]

-- Any feasible weight >3 on an intersecting four-set family implies that
-- the entire family is exactly the 13 lines of a projective plane.
theorem four_family_is_plane (E : Finset (Finset PLabel)) (w₀ : Finset PLabel→ℝ)
    (hcard : ∀ A∈E,A.card=4) (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (h₀ : ∀ A∈E,0≤w₀ A) (hl₀ : ∀ v,load E w₀ v≤1)
    (hW₀ : 3<∑ A∈E,w₀ A) :
    E.card=13 ∧ (∀ v,supportDegree E v=4) ∧
    (∀ A∈E,∀ B∈E,A≠B → (A∩B).card=1) := by
  obtain ⟨S,hSE,w,hw,hl,hW,hactive⟩ := extremal_fractional_support E w₀ hcard h₀ hl₀ hW₀
  have hs (A : Finset PLabel) (hA : A∈S) := hcard A (hSE hA)
  have hm (A : Finset PLabel) (hA : A∈S) (B : Finset PLabel) (hB : B∈S) := hmeet A (hSE hA) B (hSE hB)
  obtain ⟨hS,hdegree⟩ := fractional_support_rigid S w hs hm hw hl hW hactive
  have hES : E⊆S := by
    intro A hA
    exact other_four_set_is_line S hS hs hdegree hm A (hcard A hA) (fun B hB => hmeet A hA B (hSE hB))
  have heq : E=S := Subset.antisymm hES hSE
  rw [heq]
  exact ⟨hS,hdegree,fun A hA B hB hab => linear_plane_intersections S hS hs hdegree hm A B hA hB hab⟩
#print axioms extremal_fractional_support
#print axioms four_family_is_plane
end DotLean001
