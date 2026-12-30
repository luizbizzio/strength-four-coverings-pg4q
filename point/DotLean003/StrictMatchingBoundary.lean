import DotLean003.StrictMatchingBase
open Finset
open scoped BigOperators
namespace DotLean003.Strict
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Move along a direction until the first positive linear constraint slack vanishes.
-- All previously tight constraints are fixed. The new boundary is exact over ℝ.
theorem first_boundary_step (slack slope : ι → ℝ)
    (hs : ∀ i,0≤slack i) (hfix : ∀ i, slack i=0 → slope i=0)
    (hex : ∃ i,0<slope i) :
    ∃ t : ℝ, 0<t ∧ (∀ i,0≤slack i-t*slope i) ∧
      (∀ i,slack i=0 → slack i-t*slope i=0) ∧
      ∃ i,0<slack i ∧ slack i-t*slope i=0 := by
  classical
  let C : Finset ι := univ.filter (fun i => 0<slope i)
  have hC : C.Nonempty := by
    obtain ⟨i,hi⟩ := hex
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let R : Finset ℝ := C.image (fun i => slack i/slope i)
  have hR : R.Nonempty := hC.image _
  let t := R.min' hR
  have htmem : t∈R := min'_mem _ _
  obtain ⟨i,hi,hit⟩ := mem_image.mp htmem
  have hi' : 0<slope i := (mem_filter.mp hi).2
  have hsil : 0<slack i := by
    by_contra! hn
    have hz : slack i=0 := le_antisymm hn (hs i)
    have hzero := hfix i hz
    linarith
  have ht : 0<t := by rw [←hit]; positivity
  refine ⟨t,ht,?_,?_,⟨i,hsil,?_⟩⟩
  · intro j
    by_cases hj : 0<slope j
    · have hjC : j∈C := mem_filter.mpr ⟨mem_univ _,hj⟩
      have hjR : slack j/slope j∈R := mem_image_of_mem _ hjC
      have hleast : t≤slack j/slope j := min'_le _ _ hjR
      have hm := (le_div_iff₀ hj).mp hleast
      linarith
    · have hn : t*slope j≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (le_of_not_gt hj)
      linarith [hs j]
  · intro j hj
    rw [hj,hfix j hj,mul_zero,sub_zero]
  · have he := (div_eq_iff (ne_of_gt hi')).mp hit
    linarith
#print axioms first_boundary_step
end DotLean003.Strict
