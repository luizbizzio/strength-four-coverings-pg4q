import DotLean003.StrictMatchingImprove
open Finset
open scoped BigOperators
namespace DotLean003.Strict
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]

theorem extremal_fractional_support (E : Finset (Finset PLabel)) (w₀ : Finset PLabel→ℝ)
    (hcard : ∀ A∈E,0<A.card)
    (h₀ : ∀ A∈E,0≤w₀ A) (hl₀ : ∀ v,load E w₀ v≤1)
    (q : ℕ) (hW₀ : (q:ℝ)<∑ A∈E,w₀ A) :
    ∃ S⊆E, ∃ w : Finset PLabel→ℝ,
      (∀ A∈S,0<w A) ∧ (∀ v,load S w v≤1) ∧
      (q:ℝ)<∑ A∈S,w A ∧ S.card≤(saturated S w).card := by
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

#print axioms extremal_fractional_support
end DotLean003.Strict
