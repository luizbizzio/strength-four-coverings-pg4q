import DotLean003.StrictMatchingKernel
open Finset
open scoped BigOperators
namespace DotLean003.Strict
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]

noncomputable def positiveSupport (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ) :
    Finset (Finset PLabel) := E.filter (fun A => 0<w A)

noncomputable def activeScore (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ) : Nat :=
    (positiveSupport E w).card + (univ.filter (fun v : PLabel => load E w v≠1)).card

theorem positiveSupport_subset (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ) :
    positiveSupport E w ⊆ E := filter_subset _ _

theorem support_load_eq (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (hn : ∀ A∈E,0≤w A) (v : PLabel) : load (positiveSupport E w) w v=load E w v := by
  classical
  unfold load positiveSupport
  rw [sum_filter]
  apply sum_congr rfl
  intro A hA
  by_cases hp : 0<w A
  · simp [hp]
  · have hz : w A=0 := le_antisymm (le_of_not_gt hp) (hn A hA)
    simp [hp,hz]

theorem support_weight_eq (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (hn : ∀ A∈E,0≤w A) : (∑ A∈positiveSupport E w,w A)=∑ A∈E,w A := by
  classical
  unfold positiveSupport
  rw [sum_filter]
  apply sum_congr rfl
  intro A hA
  by_cases hp : 0<w A
  · simp [hp]
  · have hz : w A=0 := le_antisymm (le_of_not_gt hp) (hn A hA)
    simp [hp,hz]

-- A direction on the positive support whose active loads stay fixed.
theorem active_kernel_direction (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (hbig : (saturated E w).card < (positiveSupport E w).card) :
    ∃ d : Finset PLabel→ℝ,
      (∀ A, A∉positiveSupport E w → d A=0) ∧
      (∃ A∈E, d A≠0) ∧
      (∀ v,load E w v=1 → load E d v=0) ∧
      0≤∑ A∈E,d A := by
  classical
  let S := positiveSupport E w
  let T := saturated E w
  have hc : Fintype.card {v // v∈T} < Fintype.card {A // A∈S} := by
    simpa [S,T] using hbig
  obtain ⟨u,hu,hker⟩ := nonzero_kernel_of_more_columns
    (fun (v : {v // v∈T}) (A : {A // A∈S}) => if v.1∈A.1 then (1:ℝ) else 0) hc
  let d0 : Finset PLabel→ℝ := fun A => if h : A∈S then u ⟨A,h⟩ else 0
  have hd0zero (A : Finset PLabel) (ha : A∉S) : d0 A=0 := by simp [d0,ha]
  have hd0non : ∃ A∈E,d0 A≠0 := by
    by_contra! hn
    apply hu
    funext A
    have hAE : A.1∈E := positiveSupport_subset E w A.2
    simpa [d0,A.2] using hn A.1 hAE
  have hd0load (v : PLabel) (hv : load E w v=1) : load E d0 v=0 := by
    have hvT : v∈T := mem_filter.mpr ⟨mem_univ _,hv⟩
    have hsum : (∑ A∈E,if v∈A then d0 A else 0) =
        ∑ A∈S,if v∈A then d0 A else 0 := by
      symm
      apply sum_subset (positiveSupport_subset E w)
      intro A hAE hAS
      simp [hd0zero A hAS]
    unfold load
    rw [hsum]
    have he : (∑ A∈S,if v∈A then d0 A else 0) =
        ∑ A : {A // A∈S}, (if v∈A.1 then (1:ℝ) else 0)*u A := by
      rw [←sum_attach]
      apply sum_congr rfl
      intro A hA
      by_cases hm : v∈A.1 <;> simp [d0,A.2,hm]
    rw [he]
    exact hker ⟨v,hvT⟩
  by_cases hpos : 0≤∑ A∈E,d0 A
  · exact ⟨d0,hd0zero,hd0non,hd0load,hpos⟩
  · let d := fun A => -d0 A
    refine ⟨d,?_,?_,?_,?_⟩
    · intro A hA; simp [d,hd0zero A hA]
    · obtain ⟨A,hAE,hn⟩ := hd0non
      exact ⟨A,hAE,by simp [d,hn]⟩
    · intro v hv
      have he : load E d v = -load E d0 v := by
        unfold load d
        rw [←sum_neg_distrib]
        apply sum_congr rfl
        intro A hA
        by_cases hm : v∈A <;> simp [hm]
      simp [he,hd0load v hv]
    · dsimp [d]
      rw [sum_neg_distrib]
      linarith
#print axioms active_kernel_direction
end DotLean003.Strict
