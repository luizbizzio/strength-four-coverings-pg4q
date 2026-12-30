import Mathlib

/-! The strengthened equality argument in Section 8.1. The constrained
sum-of-squares bound is proved without enumeration or a heuristic optimizer.
The maximum-entry split works even for nonnegative real excesses. -/

namespace DotLean003
open Finset
open scoped BigOperators

theorem sum_sq_le_total_sq {α : Type*} (s : Finset α) (e : α → ℝ)
    (he : ∀ x ∈ s, 0 ≤ e x) :
    (∑ x ∈ s, (e x)^2) ≤ (∑ x ∈ s, e x)^2 := by
  classical
  calc
    (∑ x ∈ s, (e x)^2) ≤ ∑ x ∈ s, (e x)*(∑ y ∈ s, e y) := by
      apply sum_le_sum
      intro i hi
      have hm : e i ≤ ∑ x ∈ s, e x := single_le_sum he hi
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hm (he i hi)
    _ = _ := by rw [← sum_mul, pow_two]

/-- The optimal line excess square bound when η=1. The proof does not assume
an optimizing vector exists: it applies to every finite vector of excesses
with 0≤e≤q−1 and total q+1. -/
theorem line_excess_square_bound {α : Type*} (s : Finset α) (e : α → ℝ)
    {q : ℝ} (hq : 4 ≤ q) (he : ∀ x ∈ s, 0 ≤ e x)
    (hcap : ∀ x ∈ s, e x ≤ q-1)
    (hsum : ∑ x ∈ s, e x = q+1) :
    (∑ x ∈ s, (e x)^2) ≤ (q-1)^2+4 := by
  classical
  have hne : s.Nonempty := by
    by_contra h
    have h0 : s=∅ := not_nonempty_iff_eq_empty.mp h
    rw [h0] at hsum
    simp at hsum
    linarith
  obtain ⟨i,hi,hmax⟩ := exists_max_image s e hne
  by_cases hm : e i ≤ (q+1)/2
  · have hs : (∑ x ∈ s, (e x)^2) ≤ ∑ x ∈ s, ((q+1)/2)*(e x) := by
      apply sum_le_sum
      intro j hj
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (le_trans (hmax j hj) hm) (he j hj)
    rw [← mul_sum, hsum] at hs
    nlinarith only [hs, sq_nonneg (q-3)]
  · have hmaxCap := hcap i hi
    have hrest : ∑ x ∈ s.erase i, e x = q+1-e i := by
      have h := sum_erase_add s e hi
      rw [hsum] at h
      linarith
    have hrestSq := sum_sq_le_total_sq (s.erase i) e (fun x hx =>
      he x (mem_of_mem_erase hx))
    rw [hrest] at hrestSq
    have hsplit := sum_erase_add s (fun x => (e x)^2) hi
    have hp := mul_nonneg (sub_nonneg.mpr hmaxCap)
      (show 0 ≤ e i-2 by have hm' : (q+1)/2 < e i := lt_of_not_ge hm; linarith)
    calc
      (∑ x ∈ s, (e x)^2) = (∑ x ∈ s.erase i, (e x)^2)+e i^2 := by
        exact hsplit.symm
      _ ≤ (q+1-e i)^2+e i^2 := add_le_add_right hrestSq _
      _ ≤ (q-1)^2+4 := by nlinarith only [hp]

/-- The revised line bound d(L)≤−q+3. This proves the actual quantitative
contradiction with nonnegative block deviations at η=1 for every q≥4. -/
theorem line_eta_one_bound {α : Type*} (s : Finset α) (e : α → ℝ)
    {q d : ℝ} (hq : 4 ≤ q) (he : ∀ x ∈ s, 0 ≤ e x)
    (hcap : ∀ x ∈ s, e x ≤ q-1)
    (hsum : ∑ x ∈ s, e x = q+1)
    (hd : d = -q*(q+1)/2 + ∑ x ∈ s, e x*(e x+1)/2) :
    d ≤ -q+3 := by
  have hsq := line_excess_square_bound s e hq he hcap hsum
  have hsumEq :
      (∑ x ∈ s, e x*(e x+1)/2) =
      ((∑ x ∈ s, (e x)^2)+(∑ x ∈ s,e x))/2 := by
    calc
      _ = ∑ x ∈ s, ((e x)^2/2+e x/2) := by
        apply sum_congr rfl
        intro x hx
        ring
      _ = _ := by rw [sum_add_distrib, ← sum_div, ← sum_div]; ring
  rw [hsumEq, hsum] at hd
  nlinarith only [hsq,hd]

theorem line_eta_one_impossible {α : Type*} (s : Finset α) (e : α → ℝ)
    {q d : ℝ} (hq : 4 ≤ q) (he : ∀ x ∈ s, 0 ≤ e x)
    (hcap : ∀ x ∈ s, e x ≤ q-1)
    (hsum : ∑ x ∈ s, e x = q+1)
    (hd : d = -q*(q+1)/2 + ∑ x ∈ s, e x*(e x+1)/2)
    (hd0 : 0 ≤ d) : False := by
  have h := line_eta_one_bound s e hq he hcap hsum hd
  linarith

#print axioms line_eta_one_bound
end DotLean003
