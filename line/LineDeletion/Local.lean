/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 8 of PROOF.md: every positive pair stays strictly below its allowance, inequality (10).
-/
import LineDeletion.Transfers

set_option linter.unusedSectionVars false

namespace LineDeletion

open Finset

/-! ### The polynomial comparisons -/

/-- `H₀(f) = l (B + P f - n (n + f)) + (n + 1) ^ 2`. -/
def H0 (q F : ℚ) : ℚ :=
  (q + 1) * (-q ^ 3 - 3 * q ^ 2 + (2 * q ^ 4 + 2 * q ^ 3 + 3 * q ^ 2 - 2 * q - 1) * F
    - (q ^ 2 + q + 1) * (q ^ 2 + q + 1 + F)) + (q ^ 2 + q + 2) ^ 2

/-- `R₀(f) = (Q - 3) H₀(f) - l n (k - 2 Q + (k - 2) f)`. -/
def R0 (q F : ℚ) : ℚ :=
  (q ^ 2 - 3) * H0 q F - (q + 1) * (q ^ 2 + q + 1)
    * (q ^ 3 + q ^ 2 + q - 2 * q ^ 2 + (q ^ 3 + q ^ 2 + q - 2) * F)

/-- `J₀ = (c - 1) C`. -/
def J0 (q : ℚ) : ℚ := 2 * q ^ 2 * (q ^ 2 + q - 2)

section Rows

variable {q : ℚ}

lemma row1 (hq : 3 ≤ q) : (q + 1) * (q - 1) * (q ^ 2 + q + 1) < H0 q 1 := by
  obtain ⟨z, hz⟩ : ∃ z, q = 3 + z := ⟨q - 3, by ring⟩
  have h0 : 0 ≤ z := by linarith
  have e : H0 q 1 - (q + 1) * (q - 1) * (q ^ 2 + q + 1)
      = 92 + 270 * z + 230 * z ^ 2 + 86 * z ^ 3 + 15 * z ^ 4 + z ^ 5 := by
    rw [hz]; unfold H0; ring
  have : 0 < H0 q 1 - (q + 1) * (q - 1) * (q ^ 2 + q + 1) := by rw [e]; positivity
  linarith

lemma row2 (hq : 3 ≤ q) : (q + 1) * J0 q < H0 q 2 := by
  obtain ⟨z, hz⟩ : ∃ z, q = 3 + z := ⟨q - 3, by ring⟩
  have h0 : 0 ≤ z := by linarith
  have e : H0 q 2 - (q + 1) * J0 q
      = 368 + 579 * z + 350 * z ^ 2 + 105 * z ^ 3 + 16 * z ^ 4 + z ^ 5 := by
    rw [hz]; unfold H0 J0; ring
  have : 0 < H0 q 2 - (q + 1) * J0 q := by rw [e]; positivity
  linarith

lemma row3 (hq : 3 ≤ q) : 0 < R0 q 2 := by
  obtain ⟨z, hz⟩ : ∃ z, q = 3 + z := ⟨q - 3, by ring⟩
  have h0 : 0 ≤ z := by linarith
  have e : R0 q 2 = 1588 + 8411 * z + 11859 * z ^ 2 + 7844 * z ^ 3 + 2849 * z ^ 4 + 588 * z ^ 5
      + 65 * z ^ 6 + 3 * z ^ 7 := by
    rw [hz]; unfold R0 H0; ring
  rw [e]; positivity

lemma row4 (hq : 3 ≤ q) : (q + 1) * (q ^ 2 - 3) * J0 q < R0 q 3 := by
  obtain ⟨z, hz⟩ : ∃ z, q = 3 + z := ⟨q - 3, by ring⟩
  have h0 : 0 ≤ z := by linarith
  have e : R0 q 3 - (q + 1) * (q ^ 2 - 3) * J0 q = 696 + 7208 * z + 11102 * z ^ 2
      + 7524 * z ^ 3 + 2757 * z ^ 4 + 573 * z ^ 5 + 64 * z ^ 6 + 3 * z ^ 7 := by
    rw [hz]; unfold R0 H0 J0; ring
  have : 0 < R0 q 3 - (q + 1) * (q ^ 2 - 3) * J0 q := by rw [e]; positivity
  linarith

lemma row5 (hq : 3 ≤ q) : 3 * ((q + 1) * (q ^ 2 - 3) * J0 q) < R0 q 6 := by
  obtain ⟨z, hz⟩ : ∃ z, q = 3 + z := ⟨q - 3, by ring⟩
  have h0 : 0 ≤ z := by linarith
  have e : R0 q 6 - 3 * ((q + 1) * (q ^ 2 - 3) * J0 q) = 2340 + 14903 * z + 20939 * z ^ 2
      + 13488 * z ^ 3 + 4775 * z ^ 4 + 970 * z ^ 5 + 107 * z ^ 6 + 5 * z ^ 7 := by
    rw [hz]; unfold R0 H0 J0; ring
  have : 0 < R0 q 6 - 3 * ((q + 1) * (q ^ 2 - 3) * J0 q) := by rw [e]; positivity
  linarith

lemma row6 (hq : 3 ≤ q) : (q + 1) * (q ^ 2 - 3) * J0 q < 2 * (R0 q 3 - R0 q 2) := by
  obtain ⟨z, hz⟩ : ∃ z, q = 3 + z := ⟨q - 3, by ring⟩
  have h0 : 0 ≤ z := by linarith
  have e : 2 * (R0 q 3 - R0 q 2) - (q + 1) * (q ^ 2 - 3) * J0 q = 2536 + 8898 * z
      + 10594 * z ^ 2 + 6284 * z ^ 3 + 2110 * z ^ 4 + 412 * z ^ 5 + 44 * z ^ 6 + 2 * z ^ 7 := by
    rw [hz]; unfold R0 H0 J0; ring
  have : 0 < 2 * (R0 q 3 - R0 q 2) - (q + 1) * (q ^ 2 - 3) * J0 q := by rw [e]; positivity
  linarith

lemma J0_nonneg (hq : 3 ≤ q) : 0 ≤ J0 q := by
  unfold J0; exact mul_nonneg (by positivity) (by nlinarith)

/-- `3 ≤ f`: one core and all possible other transfers. -/
lemma R0_three (hq : 3 ≤ q) {F : ℚ} (hF : 3 ≤ F) : (q + 1) * (q ^ 2 - 3) * J0 q < R0 q F := by
  have h1 := row4 hq
  have h2 := row6 hq
  have h3 := mul_nonneg (mul_nonneg (show 0 ≤ q + 1 by linarith)
    (show 0 ≤ q ^ 2 - 3 by nlinarith)) (J0_nonneg hq)
  have e : R0 q F = R0 q 3 + (F - 3) * (R0 q 3 - R0 q 2) := by unfold R0 H0; ring
  have h4 := mul_nonneg (show 0 ≤ F - 3 by linarith) (show 0 ≤ R0 q 3 - R0 q 2 by linarith)
  linarith

/-- `6 ≤ f`: at most `f / 2` cores and all possible other transfers. -/
lemma R0_six (hq : 3 ≤ q) {F : ℚ} (hF : 6 ≤ F) :
    F / 2 * ((q + 1) * (q ^ 2 - 3) * J0 q) < R0 q F := by
  have h1 := row5 hq
  have h2 := row6 hq
  have e : R0 q F = R0 q 6 + (F - 6) * (R0 q 3 - R0 q 2) := by unfold R0 H0; ring
  have h4 := mul_nonneg (show 0 ≤ F - 6 by linarith)
    (show 0 ≤ 2 * (R0 q 3 - R0 q 2) - (q + 1) * (q ^ 2 - 3) * J0 q by linarith)
  linarith

end Rows

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- What `ab` receives from the cores. -/
noncomputable def jc (q : ℕ) (𝓑 : Finset (Finset X)) (a b : X) : ℚ :=
  ∑ S ∈ coresAt q 𝓑 a b, Cfg.coreShare q 𝓑 S

/-- `Δ` summed over a set of blocks with one more block. -/
lemma DD_insert {q : ℕ} {T : Finset (Finset X)} {E : Finset X} (hE : E ∉ T) :
    DD q (insert E T) = DD q T + 2 * ∑ B ∈ T, D q B E := by
  have e : ∑ B ∈ T, D q E B = ∑ B ∈ T, D q B E := sum_congr rfl fun B _ => D_comm _ _ _
  have e0 : D q E E = 0 := by unfold D; simp
  rw [DD, DD, sum_product, sum_product, sum_insert hE, sum_insert hE, e0, e,
    sum_congr rfl fun B _ => sum_insert (f := fun C => D q B C) hE, sum_add_distrib]
  ring

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- The uniform saving from (1): `l d_p < l n (n + f) - (n + 1) ^ 2` for `f ≥ 1`. -/
lemma dd_lt (h : Cfg q 𝓑) {a b : X} (hf : 1 ≤ f q 𝓑 a b) :
    ((q : ℤ) + 1) * dd q 𝓑 a b
      < (q + 1) * ((q ^ 2 + q + 1) * (q ^ 2 + q + 1 + f q 𝓑 a b)) - (q ^ 2 + q + 2) ^ 2 := by
  have hq := h.hqz
  have h1 := h.DD_le (Q_sub 𝓑 a b)
  have h2 : (#(Q 𝓑 a b) : ℤ) = q ^ 2 + q + 1 + f q 𝓑 a b := by unfold f; ring
  change _ * dd q 𝓑 a b ≤ _ at h1
  rw [h2] at h1
  set d := dd q 𝓑 a b
  set u : ℤ := (q : ℤ) ^ 2 + q + 1 + f q 𝓑 a b with hu
  have hu1 : (q : ℤ) ^ 2 + q + 2 ≤ u := by linarith
  have h3 : ((q : ℤ) ^ 2 + q + 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu1 2
  -- divide by `q`
  have h4 : (q : ℤ) * (((q : ℤ) ^ 2 + 1) * ((q + 1) * d - (q + 1) * ((q ^ 2 + q + 1) * u)))
      ≤ q * (-((q ^ 2 + q + 1) * u ^ 2)) := by linarith
  have h5 := le_of_mul_le_mul_left h4 (by linarith)
  have h6 : ((q : ℤ) ^ 2 + 1) * ((q + 1) * d - (q + 1) * ((q ^ 2 + q + 1) * u))
      < (q ^ 2 + 1) * (-(q ^ 2 + q + 2) ^ 2) := by
    have h7 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ q ^ 2 + q + 1 by positivity)
    have h8 : (0 : ℤ) < q * (q ^ 2 + q + 2) ^ 2 := by positivity
    linarith
  have h9 := lt_of_mul_lt_mul_left h6 (by positivity)
  linarith

/-- Charges up to `H₀(f) / l` are allowed. -/
lemma fits (h : Cfg q 𝓑) {a b : X} (hf : 1 ≤ f q 𝓑 a b) {j : ℚ}
    (hj : (q + 1) * j ≤ H0 q (f q 𝓑 a b)) :
    (dd q 𝓑 a b : ℚ) + j < allow q (f q 𝓑 a b) := by
  have h1 : ((q : ℚ) + 1) * dd q 𝓑 a b
      < (q + 1) * ((q ^ 2 + q + 1) * (q ^ 2 + q + 1 + f q 𝓑 a b)) - (q ^ 2 + q + 2) ^ 2 := by
    exact_mod_cast h.dd_lt hf
  have h2 : ((allow q (f q 𝓑 a b) : ℤ) : ℚ) = -(q : ℚ) ^ 3 - 3 * q ^ 2
      + (2 * (q : ℚ) ^ 4 + 2 * q ^ 3 + 3 * q ^ 2 - 2 * q - 1) * f q 𝓑 a b := by
    unfold allow; push_cast; ring
  rw [h2]
  unfold H0 at hj
  have h3 : (0 : ℚ) < q + 1 := by positivity
  refine lt_of_mul_lt_mul_left ?_ h3.le
  linarith

lemma jc_le (h : Cfg q 𝓑) (a b : X) : jc q 𝓑 a b ≤ #(coresAt q 𝓑 a b) * J0 q := by
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun S hS => h.coreShare_le (mem_coresAt.1 hS).1

/-- Charges with `M J₀` from cores and any number of other transfers fit if
`l (Q - 3) M J₀ ≤ R₀(f)`. -/
lemma fits_R0 (h : Cfg q 𝓑) {a b : X} (hab : a ≠ b) (hf : 1 ≤ f q 𝓑 a b) {M : ℚ}
    (hM : (#(coresAt q 𝓑 a b) : ℚ) ≤ M)
    (hR : M * ((q + 1) * (q ^ 2 - 3) * J0 q) ≤ R0 q (f q 𝓑 a b)) :
    (dd q 𝓑 a b : ℚ) + (jc q 𝓑 a b + jn q 𝓑 a b) < allow q (f q 𝓑 a b) := by
  have hq : (3 : ℚ) ≤ q := by exact_mod_cast h.hq
  refine h.fits hf ?_
  have h1 := (h.jc_le a b).trans (mul_le_mul_of_nonneg_right hM (J0_nonneg hq))
  have h2 := h.jn_le a b fun y hy => (h.inc_spec hy).2.2.2.2.2.1
  have h3 : (#(inc q 𝓑 a b) : ℚ) * (q ^ 2 - 3)
      ≤ q ^ 3 + q ^ 2 + q - 2 * q ^ 2 + (q ^ 3 + q ^ 2 + q - 2) * f q 𝓑 a b := by
    exact_mod_cast h.inc_card hab
  have hQ : (0 : ℚ) < q ^ 2 - 3 := by nlinarith
  have hn : (0 : ℚ) ≤ (q + 1) * (q ^ 2 + q + 1) := by positivity
  refine le_of_mul_le_mul_left ?_ hQ
  have h4 := mul_le_mul_of_nonneg_left h3 hn
  have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (q ^ 2 - 3) * (q + 1) by positivity)
  have h6 := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ (q ^ 2 - 3) * (q + 1) by positivity)
  unfold R0 at hR
  linarith

/-- The case `f = 1` with a core. -/
lemma core_one (h : Cfg q 𝓑) {a b : X} (hab : a ≠ b) (hf : f q 𝓑 a b = 1) {S : Finset X}
    (hS : IsCore q 𝓑 S) (ha : a ∈ S) (hb : b ∈ S) :
    (dd q 𝓑 a b : ℚ) + coreShare q 𝓑 S < allow q 1 := by
  have hq := h.hqz
  have hsub : through 𝓑 S ⊆ Q 𝓑 a b := through_subset_Q ha hb
  have hT := core_card_through hS
  -- the one block `E` through the pair outside the core
  obtain ⟨E, hE⟩ : ∃ E, Q 𝓑 a b \ through 𝓑 S = {E} := by
    rw [← card_eq_one]
    have h3 := card_sdiff_add_card_eq_card hsub
    unfold f at hf; omega
  have hEm : E ∈ Q 𝓑 a b \ through 𝓑 S := by rw [hE]; exact mem_singleton_self E
  obtain ⟨hEQ, hET⟩ := mem_sdiff.1 hEm
  obtain ⟨hEB, haE, hbE⟩ := mem_Q.1 hEQ
  have hQ : Q 𝓑 a b = insert E (through 𝓑 S) := by
    rw [← sdiff_union_of_subset hsub, hE]; rfl
  set t := ∑ B ∈ through 𝓑 S, D q B E with ht
  have hdd : dd q 𝓑 a b ≤ q ^ 2 - q ^ 3 + 2 * t := by
    rw [dd, hQ, DD_insert hET]; linarith [h.core_DD hS]
  set u := #(S ∩ E) with hu
  have hu2 : (2 : ℤ) ≤ u := by
    have : #({a, b} : Finset X) ≤ #(S ∩ E) := card_le_card fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_inter.2 ⟨ha, haE⟩
      · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hb, hbE⟩
    rw [card_pair hab] at this
    exact_mod_cast this
  have huq : (u : ℤ) ≤ q + 1 := by
    have := card_le_card (inter_subset_left : S ∩ E ⊆ S)
    rw [core_card hS] at this; exact_mod_cast this
  -- `t ≤ q ^ 2 (u - 1) - 1`
  have htu : t ≤ q ^ 2 * (u - 1) - 1 := by
    have e1 : t = ∑ z ∈ E, (cnt (through 𝓑 S) z : ℤ) - (q ^ 2 + q + 1) * (q ^ 2 + q + 1) := by
      have : ∀ B ∈ through 𝓑 S, D q B E = (#(E ∩ B) : ℤ) - (q ^ 2 + q + 1) := fun B hB => by
        rw [D, ite_eq_right fun h0 : B = E => hET (h0 ▸ hB), inter_comm]
      rw [ht, sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, hT, ← Nat.cast_sum,
        ← Nat.cast_sum, sum_cnt]
    have e2 : ∑ z ∈ E, (cnt (through 𝓑 S) z : ℤ)
        = ∑ z ∈ E ∩ S, (cnt (through 𝓑 S) z : ℤ) + ∑ z ∈ E \ S, (cnt (through 𝓑 S) z : ℤ) :=
      (sum_inter_add_sum_sdiff E S _).symm
    have e3 : ∑ z ∈ E ∩ S, (cnt (through 𝓑 S) z : ℤ) = u * (q ^ 2 + q + 1) := by
      rw [hu, inter_comm S E, ← nsmul_eq_mul]
      refine sum_eq_card_nsmul fun z hz => ?_
      rw [cnt_eq_card fun B hB => (mem_through.1 hB).2 (mem_inter.1 hz).2, hT]
    have e4 := h.core_tail hS (P := E \ S) sdiff_disjoint
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at e4
    have e5 : (#(E \ S) : ℤ) + u = q ^ 3 + q ^ 2 + q := by
      rw [← h.sizez hEB, hu, inter_comm S E]; exact_mod_cast card_sdiff_add_card_inter E S
    have e6 : (#(E \ S) : ℤ) = q ^ 3 + q ^ 2 + q - u := by linarith
    rw [e6] at e4
    rw [e1, e2, e3]
    linarith
  -- all pairs in `S ∩ E` are positive
  have hrm : (u : ℤ) * (u - 1) ≤ rho q 𝓑 S := le_rho inter_subset_left (by
    intro c hc d hd _ h0
    rw [mem_inter] at hc hd
    exact hET (core_Q_eq hS hc.1 hd.1 h0 ▸ mem_Q.2 ⟨hEB, hc.2, hd.2⟩))
  -- conclusion
  have hsum := tau_add_rho hS
  set P := rho q 𝓑 S with hP
  have hP2 : (2 : ℤ) ≤ P := h.two_le_rho hS
  have key : ((u : ℤ) - 2) * P + 2 * (q * (q + 1)) ≤ q * (q + 1) * P := by
    rcases hu2.eq_or_lt with h2 | h2
    · rw [← h2]
      have := mul_le_mul_of_nonneg_left hP2 (show (0 : ℤ) ≤ q * (q + 1) by positivity)
      linarith
    · have h3 : (6 : ℤ) ≤ P := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3
        (show (0 : ℤ) ≤ q * (q + 1) - (u - 2) by nlinarith)
      nlinarith
  have hP0 : (0 : ℚ) < P := by
    have : (0 : ℤ) < P := by linarith
    exact_mod_cast this
  have key' : ((u : ℚ) - 2) * P + 2 * (q * (q + 1)) ≤ q * (q + 1) * P := by exact_mod_cast key
  have hsum' : (tau q 𝓑 S : ℚ) = q * (q + 1) - P := by
    have : (tau q 𝓑 S : ℚ) + P = q * (q + 1) := by exact_mod_cast hsum
    linarith
  have hshare : coreShare q 𝓑 S ≤ 2 * q ^ 2 * (q * (q + 1) - (u - 2) - 2) := by
    rw [coreShare, ← hP, hsum', div_le_iff₀ hP0]
    have := mul_le_mul_of_nonneg_left key' (show (0 : ℚ) ≤ 2 * q ^ 2 by positivity)
    linarith
  have hdd' : (dd q 𝓑 a b : ℚ) ≤ q ^ 2 - q ^ 3 + 2 * (q ^ 2 * (u - 1) - 1) := by
    have : dd q 𝓑 a b ≤ q ^ 2 - q ^ 3 + 2 * (q ^ 2 * (u - 1) - 1) := by linarith
    exact_mod_cast this
  have hal : ((allow q 1 : ℤ) : ℚ) = -(q : ℚ) ^ 3 - 3 * q ^ 2
      + (2 * (q : ℚ) ^ 4 + 2 * q ^ 3 + 3 * q ^ 2 - 2 * q - 1) := by
    unfold allow; push_cast; ring
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast h.hq
  have h9 : (0 : ℚ) < (q - 1) ^ 2 := by
    have : (0 : ℚ) < q - 1 := by linarith
    positivity
  rw [hal]
  linarith

/-- Inequality (10): every positive pair stays strictly below its allowance. -/
theorem local_bound (h : Cfg q 𝓑) {a b : X} (hab : a ≠ b) (hf0 : f q 𝓑 a b ≠ 0) :
    (dd q 𝓑 a b : ℚ) + (jc q 𝓑 a b + jn q 𝓑 a b) < allow q (f q 𝓑 a b) := by
  have hq := h.hqz
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast h.hq
  have hf : 1 ≤ f q 𝓑 a b := lt_of_le_of_ne (h.f_nonneg hab) hf0.symm
  have hJ := J0_nonneg hq'
  have hlQ : (0 : ℚ) ≤ (q + 1) * (q ^ 2 - 3) * J0 q :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith)) hJ
  -- at most one core below `f = 6`
  have hone : f q 𝓑 a b < 6 → #(coresAt q 𝓑 a b) ≤ 1 := by
    intro h6
    by_contra! hcon
    have := h.f_ge_of_two hcon
    nlinarith
  -- a core excludes other transfers below `f = 3`
  have hexcl : f q 𝓑 a b < 3 → ∀ S ∈ coresAt q 𝓑 a b, jn q 𝓑 a b ≤ 0 := by
    intro h3 S hS
    have := h.jn_le a b (c := 0) fun y hy => by
      have := h.core_and_inc hS hy
      nlinarith
    rwa [mul_zero] at this
  rcases lt_or_ge (f q 𝓑 a b) 3 with h3 | h3
  · rcases (show f q 𝓑 a b = 1 ∨ f q 𝓑 a b = 2 by omega) with h1 | h2
    · -- `f = 1`
      rcases (coresAt q 𝓑 a b).eq_empty_or_nonempty with h0 | ⟨S, hS⟩
      · have hjc : jc q 𝓑 a b = 0 := by rw [jc, h0, sum_empty]
        refine h.fits hf ?_
        rw [hjc, zero_add, h1, Int.cast_one]
        have hr := row1 hq'
        rcases h.hq.eq_or_lt with hq3 | hq4
        · have h45 := h.jn_one_three hq3.symm h1
          have hq3' : (q : ℚ) = 3 := by exact_mod_cast hq3.symm
          have : H0 3 1 = 196 := by unfold H0; norm_num
          rw [hq3', this]
          linarith
        · have := mul_le_mul_of_nonneg_left (h.jn_one_big hq4 h1)
            (show (0 : ℚ) ≤ (q : ℚ) + 1 by positivity)
          linarith
      · obtain ⟨c, ha, hb⟩ := mem_coresAt.1 hS
        have hjc : jc q 𝓑 a b = coreShare q 𝓑 S := by
          have : coresAt q 𝓑 a b = {S} :=
            eq_singleton_iff_unique_mem.2 ⟨hS, fun S' hS' =>
              card_le_one.1 (hone (by linarith)) S' hS' S hS⟩
          rw [jc, this, sum_singleton]
        have h4 := h.core_one hab h1 c ha hb
        have h5 := hexcl h3 S hS
        rw [hjc, h1]
        linarith
    · -- `f = 2`
      rcases (coresAt q 𝓑 a b).eq_empty_or_nonempty with h0 | ⟨S, hS⟩
      · refine h.fits_R0 hab hf (M := 0) (by rw [h0]; simp) ?_
        rw [zero_mul, h2]
        exact_mod_cast (row3 hq').le
      · refine h.fits hf ?_
        have h4 := h.jc_le a b
        have h5 : (#(coresAt q 𝓑 a b) : ℚ) ≤ 1 := by exact_mod_cast hone (by linarith)
        have h6 := mul_le_mul_of_nonneg_right h5 hJ
        have h7 := hexcl h3 S hS
        have h8 := mul_le_mul_of_nonneg_left (show jc q 𝓑 a b + jn q 𝓑 a b ≤ J0 q by linarith)
          (show (0 : ℚ) ≤ (q : ℚ) + 1 by positivity)
        have h9 := row2 hq'
        rw [h2]
        push_cast
        linarith
  · have hF3 : (3 : ℚ) ≤ f q 𝓑 a b := by exact_mod_cast h3
    rcases lt_or_ge (f q 𝓑 a b) 6 with h6 | h6
    · refine h.fits_R0 hab hf (M := 1) (by exact_mod_cast hone h6) ?_
      rw [one_mul]
      exact (R0_three hq' hF3).le
    · have hF6 : (6 : ℚ) ≤ f q 𝓑 a b := by exact_mod_cast h6
      refine h.fits_R0 hab hf (M := (f q 𝓑 a b : ℚ) / 2) ?_ (R0_six hq' hF6).le
      have : 2 * (#(coresAt q 𝓑 a b) : ℚ) ≤ f q 𝓑 a b := by exact_mod_cast h.cores_le hab h6
      linarith

end Cfg

end LineDeletion
