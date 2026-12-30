import Mathlib
open Finset
open scoped BigOperators
namespace DotLean001
abbrev PLabel := Fin 13
def load (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ) (v : PLabel) : ℝ :=
  ∑ B ∈ E, if v ∈ B then w B else 0

-- The supported line meets each supported line; its own four incidences add 3w.
theorem line_load_ge (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ)
    (A : Finset PLabel) (hA : A ∈ E)
    (hcard : ∀ B∈E, B.card=4)
    (hinter : ∀ B∈E, (A∩B).Nonempty)
    (hnonneg : ∀ B∈E, 0≤w B) :
    (∑ v ∈ A, load E w v) ≥ (∑ B ∈ E, w B) + 3*w A := by
  have heq : (∑ v ∈ A, load E w v) =
      ∑ B ∈ E, ((A∩B).card : ℝ)*w B := by
    simp only [load]
    rw [sum_comm]
    apply sum_congr rfl
    intro B hB
    rw [← sum_filter]
    have hf : A.filter (fun v => v∈B) = A∩B := by ext v; simp
    rw [hf]
    simp [nsmul_eq_mul]
  rw [heq]
  have hb : ∀ B∈E, w B + (if B=A then 3*w A else 0) ≤ ((A∩B).card : ℝ)*w B := by
    intro B hB
    by_cases hBA : B=A
    · subst B
      simp [hcard A hA]
      <;> linarith
    · have hc : 1≤(A∩B).card := card_pos.mpr (hinter B hB)
      have hcR : (1 : ℝ)≤((A∩B).card : ℝ) := by exact_mod_cast hc
      simp [hBA]
      calc
        w B = 1*w B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcR (hnonneg B hB)
  have hs := sum_le_sum hb
  rw [sum_add_distrib] at hs
  simpa [hA] using hs

theorem supported_weight_lt_third (E : Finset (Finset PLabel)) (w : Finset PLabel → ℝ)
    (A : Finset PLabel) (hA : A ∈ E)
    (hcard : ∀ B∈E, B.card=4)
    (hinter : ∀ B∈E, (A∩B).Nonempty)
    (hnonneg : ∀ B∈E, 0≤w B)
    (hload : ∀ v, load E w v≤1)
    (htotal : 3 < ∑ B ∈ E, w B) :
    w A < (1:ℝ)/3 := by
  have hl := line_load_ge E w A hA hcard hinter hnonneg
  have hu : (∑ v ∈ A, load E w v) ≤ ∑ v∈ A, (1:ℝ) := sum_le_sum (fun v _ => hload v)
  simp [hcard A hA] at hu
  linarith

#print axioms line_load_ge
#print axioms supported_weight_lt_third
end DotLean001
