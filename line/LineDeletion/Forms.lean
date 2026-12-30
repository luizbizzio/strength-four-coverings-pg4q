/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 2 of PROOF.md: the spectral bound (1) and the signed count (2).
All sums run over ordered pairs, of points and of blocks. `dd` is `d_p` of PROOF.md, which also
counts both orders of two blocks.

Changes with respect to PROOF.md: no eigenvalues. The bound for `d(U)` comes from
`|N c| ^ 4 ≤ |c| ^ 2 |Nᵀ N c| ^ 2`, and `∑ s ^ 2` is an exact count.
-/
import LineDeletion.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace LineDeletion

open Finset

section Kernel

variable {X : Type*} [Fintype X] {Φ : X → X → ℤ} {l : ℤ}

/-- `w · Φ w ≤ l |w| ^ 2` for a symmetric nonnegative kernel with constant row sum `l`. -/
lemma kernel_le (h0 : ∀ x y, 0 ≤ Φ x y) (hs : ∀ x y, Φ x y = Φ y x) (hr : ∀ x, ∑ y, Φ x y = l)
    (w : X → ℤ) : ∑ x, w x * ∑ y, Φ x y * w y ≤ l * ∑ x, w x ^ 2 := by
  have e1 : ∑ x, ∑ y, Φ x y * w x ^ 2 = l * ∑ x, w x ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, hr]
  have e2 : ∑ x, ∑ y, Φ x y * w y ^ 2 = l * ∑ x, w x ^ 2 := by
    rw [sum_comm, ← e1]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs]
  have e3 : ∑ x, w x * ∑ y, Φ x y * w y = ∑ x, ∑ y, Φ x y * (w x * w y) := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have e4 : ∑ x, ∑ y, Φ x y * (w x - w y) ^ 2 = ∑ x, ∑ y, Φ x y * w x ^ 2
      + ∑ x, ∑ y, Φ x y * w y ^ 2 - 2 * ∑ x, ∑ y, Φ x y * (w x * w y) := by
    simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h2 : 0 ≤ ∑ x, ∑ y, Φ x y * (w x - w y) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h0 x y) (sq_nonneg _)
  linarith

end Kernel

variable {X : Type*} [DecidableEq X]

/-- The entry `s_{BC} - n` outside the diagonal, and `0` on it. -/
def D (q : ℕ) (B C : Finset X) : ℤ := if B = C then 0 else (#(B ∩ C) : ℤ) - (q ^ 2 + q + 1)

lemma D_comm (q : ℕ) (B C : Finset X) : D q B C = D q C B := by
  unfold D; rw [inter_comm]; simp only [eq_comm]

/-- `d(T)`: the sum of the entries over the ordered pairs of blocks of `T`. -/
def DD (q : ℕ) (T : Finset (Finset X)) : ℤ := ∑ r ∈ T ×ˢ T, D q r.1 r.2

/-- `d_p` of PROOF.md. -/
def dd (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℤ := DD q (Q 𝓑 x y)

lemma dd_comm (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : dd q 𝓑 x y = dd q 𝓑 y x := by
  unfold dd; rw [Q_comm]

/-- The entry `f_{xy}` outside the diagonal, and `0` on it. -/
def Phi (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℤ := if x = y then 0 else f q 𝓑 x y

lemma Phi_comm (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : Phi q 𝓑 x y = Phi q 𝓑 y x := by
  unfold Phi; rw [f_comm]; simp only [eq_comm]

variable [Fintype X]

/-- The ordered pairs of different points. -/
def pairs (X : Type*) [DecidableEq X] [Fintype X] : Finset (X × X) := (univ : Finset X).offDiag

lemma mem_pairs {p : X × X} : p ∈ pairs X ↔ p.1 ≠ p.2 := by simp [pairs]

lemma sum_pairs_eq (F : X → X → ℤ) :
    ∑ p ∈ pairs X, F p.1 p.2 = ∑ x, ∑ y ∈ univ.erase x, F x y := by
  refine sum_finset_product _ _ _ fun p => ?_
  rw [mem_pairs]; simp [eq_comm]

/-- Points common to a block of `U` and a block of `V`. -/
lemma sum_cnt_mul (U V : Finset (Finset X)) :
    ∑ x, (cnt U x : ℤ) * cnt V x = ∑ r ∈ U ×ˢ V, (#(r.1 ∩ r.2) : ℤ) := by
  have e1 : ∀ x : X, (cnt U x : ℤ) * cnt V x
      = ∑ _r ∈ ({B ∈ U | x ∈ B} : Finset (Finset X)) ×ˢ {B ∈ V | x ∈ B}, (1 : ℤ) := by
    intro x; rw [sum_const, card_product, cnt, cnt]; simp
  have e2 : ∀ r : Finset X × Finset X, (#(r.1 ∩ r.2) : ℤ) = ∑ _x ∈ r.1 ∩ r.2, (1 : ℤ) := by
    intro r; simp
  simp_rw [e1, e2]
  refine sum_comm' fun x r => ?_
  simp only [mem_univ, mem_product, mem_filter, mem_inter]; tauto

/-- Pairs common to two blocks, with a weight on the pair of blocks. -/
lemma sum_pairs_Q (𝓑 : Finset (Finset X)) (w : Finset X × Finset X → ℤ) :
    ∑ p ∈ pairs X, ∑ r ∈ Q 𝓑 p.1 p.2 ×ˢ Q 𝓑 p.1 p.2, w r
      = ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) * w r := by
  have e : ∀ r : Finset X × Finset X, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) * w r
      = ∑ _p ∈ (r.1 ∩ r.2).offDiag, w r := by
    intro r
    rw [sum_const, nsmul_eq_mul, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  simp_rw [e]
  refine sum_comm' fun p r => ?_
  simp only [mem_pairs, mem_product, mem_Q, mem_offDiag, mem_inter]; tauto

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

lemma Phi_nonneg (h : Cfg q 𝓑) (x y : X) : 0 ≤ Phi q 𝓑 x y := by
  unfold Phi
  split_ifs with hxy
  · exact le_rfl
  · exact h.f_nonneg hxy

lemma Phi_sum (h : Cfg q 𝓑) (x : X) : ∑ y, Phi q 𝓑 x y = (q : ℤ) ^ 2 + q := by
  rw [← add_sum_erase _ _ (mem_univ x), ← h.sum_f x, Phi, ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun y hy => by rw [Phi, ite_eq_right (ne_of_mem_erase hy).symm]

/-- `N Nᵀ = q ^ 3 I + n J + E`, applied to a vector `w`. -/
lemma NNt (h : Cfg q 𝓑) (w : X → ℤ) (z : X) :
    ∑ B ∈ 𝓑 with z ∈ B, ∑ x ∈ B, w x
      = q ^ 3 * w z + (q ^ 2 + q + 1) * ∑ x, w x + ∑ x, Phi q 𝓑 z x * w x := by
  have e1 : ∑ B ∈ 𝓑 with z ∈ B, ∑ x ∈ B, w x = ∑ x, ∑ _B ∈ Q 𝓑 z x, w x := by
    refine sum_comm' fun B x => ?_
    simp only [mem_filter, mem_univ, mem_Q]; tauto
  have e2 : ∀ x, ∑ _B ∈ Q 𝓑 z x, w x = (if z = x then (q : ℤ) ^ 3 * w x else 0)
      + (q ^ 2 + q + 1) * w x + Phi q 𝓑 z x * w x := by
    intro x
    rw [sum_const, nsmul_eq_mul, Phi]
    split_ifs with hzx
    · subst hzx
      have h1 : #(Q 𝓑 z z) = cnt 𝓑 z := by simp [Q, cnt]
      rw [h1, h.deg_eq]; ring
    · unfold f; ring
  rw [e1, sum_congr rfl fun x _ => e2 x, sum_add_distrib, sum_add_distrib, ← mul_sum]
  simp

/-- `|N c| ^ 2 ≤ k |c| ^ 2` for a vector `c` on the blocks with sum zero. -/
lemma frame (h : Cfg q 𝓑) (c : Finset X → ℤ) (hc : ∑ B ∈ 𝓑, c B = 0) :
    ∑ z, (∑ B ∈ 𝓑 with z ∈ B, c B) ^ 2 ≤ ((q : ℤ) ^ 3 + q ^ 2 + q) * ∑ B ∈ 𝓑, c B ^ 2 := by
  set y : X → ℤ := fun z => ∑ B ∈ 𝓑 with z ∈ B, c B with hy
  have hswap : ∀ F : X → Finset X → ℤ,
      ∑ B ∈ 𝓑, ∑ x ∈ B, F x B = ∑ x, ∑ B ∈ 𝓑 with x ∈ B, F x B := fun F => by
    refine sum_comm' fun B x => ?_
    simp only [mem_filter, mem_univ]; tauto
  set P := ∑ z, y z ^ 2 with hP
  have hP0 : 0 ≤ P := sum_nonneg fun z _ => sq_nonneg _
  have hσ : ∑ z, y z = 0 := by
    rw [hy, ← hswap fun _ B => c B]
    simp_rw [sum_const, nsmul_eq_mul]
    rw [sum_congr rfl fun B hB => by rw [h.sizez hB], ← mul_sum, hc, mul_zero]
  have h1 : P = ∑ B ∈ 𝓑, c B * ∑ z ∈ B, y z := by
    simp_rw [mul_sum]
    rw [hswap fun z B => c B * y z]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, sq]
  have h2 : ∑ B ∈ 𝓑, (∑ z ∈ B, y z) ^ 2 ≤ ((q : ℤ) ^ 3 + q ^ 2 + q) * P := by
    have e1 : ∑ B ∈ 𝓑, (∑ z ∈ B, y z) ^ 2 = ∑ B ∈ 𝓑, ∑ z ∈ B, y z * ∑ x ∈ B, y x :=
      sum_congr rfl fun B _ => by rw [← sum_mul, sq]
    rw [e1, hswap fun z B => y z * ∑ x ∈ B, y x]
    simp_rw [← mul_sum, h.NNt y, hσ, mul_zero, add_zero, mul_add, sum_add_distrib]
    have e2 : ∑ z, y z * ((q : ℤ) ^ 3 * y z) = q ^ 3 * P := by
      rw [hP, mul_sum]; exact sum_congr rfl fun z _ => by ring
    have e3 := kernel_le h.Phi_nonneg (Phi_comm q 𝓑) h.Phi_sum y
    rw [e2]; linarith
  have h3 : P ^ 2 ≤ (∑ B ∈ 𝓑, c B ^ 2) * ∑ B ∈ 𝓑, (∑ z ∈ B, y z) ^ 2 := by
    nth_rw 1 [h1]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : 0 ≤ ∑ B ∈ 𝓑, c B ^ 2 := sum_nonneg fun B _ => sq_nonneg _
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h2 h4)
  rcases hP0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

lemma DD_eq (h : Cfg q 𝓑) {T : Finset (Finset X)} (hT : T ⊆ 𝓑) :
    DD q T = ∑ z, (cnt T z : ℤ) ^ 2 - (q ^ 2 + q + 1) * (#T : ℤ) ^ 2 - (q ^ 3 - 1) * #T := by
  have e1 : ∀ r ∈ T ×ˢ T, D q r.1 r.2 = (#(r.1 ∩ r.2) : ℤ) - (q ^ 2 + q + 1)
      - if r.1 = r.2 then (q : ℤ) ^ 3 - 1 else 0 := by
    intro r hr
    unfold D
    split_ifs with hrr
    · have := h.sizez (hT (mem_product.1 hr).2)
      rw [hrr, inter_self, this]; ring
    · ring
  have e2 : ∑ r ∈ T ×ˢ T, (if r.1 = r.2 then (q : ℤ) ^ 3 - 1 else 0)
      = ((q : ℤ) ^ 3 - 1) * #T := by
    rw [sum_product]
    simp_rw [sum_ite_eq]
    rw [sum_ite_mem, inter_self, sum_const, nsmul_eq_mul]; ring
  rw [DD, sum_congr rfl e1, sum_sub_distrib, sum_sub_distrib, e2, ← sum_cnt_mul, sum_const,
    card_product, nsmul_eq_mul]
  simp_rw [← sq]
  push_cast; ring

/-- Spectral bound (1), first part: `b d(U) ≤ b n u - k u ^ 2`. -/
theorem DD_le (h : Cfg q 𝓑) {T : Finset (Finset X)} (hT : T ⊆ 𝓑) :
    ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q) * DD q T
      ≤ ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q) * ((q ^ 2 + q + 1) * #T)
        - (q ^ 3 + q ^ 2 + q) * (#T : ℤ) ^ 2 := by
  set b : ℤ := (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q with hb
  set u : ℤ := (#T : ℤ) with hu
  have hb0 : 0 < b := by have := h.hqz; positivity
  set c : Finset X → ℤ := fun B => (if B ∈ T then b else 0) - u with hc
  have hsub : ∀ F : Finset X → ℤ, ∑ B ∈ 𝓑, (if B ∈ T then F B else 0) = ∑ B ∈ T, F B :=
    fun F => by rw [sum_ite_mem, inter_eq_right.2 hT]
  have e0 : ∑ B ∈ 𝓑, c B = 0 := by
    rw [sum_sub_distrib, hsub fun _ => b, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      h.card_eq]; ring
  have e1 : ∑ B ∈ 𝓑, c B ^ 2 = b ^ 2 * u - b * u ^ 2 := by
    have : ∀ B, c B ^ 2 = (if B ∈ T then b ^ 2 - 2 * b * u else 0) + u ^ 2 := by
      intro B; simp only [hc]; split_ifs <;> ring
    simp_rw [this]
    rw [sum_add_distrib, hsub fun _ => b ^ 2 - 2 * b * u, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, h.card_eq]; ring
  have e2 : ∀ z, ∑ B ∈ 𝓑 with z ∈ B, c B = b * cnt T z - (q ^ 3 + q ^ 2 + q + 1) * u := by
    intro z
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← h.deg_eq z, sum_ite_mem, sum_const,
      nsmul_eq_mul]
    have : ({B ∈ 𝓑 | z ∈ B} : Finset (Finset X)) ∩ T = {B ∈ T | z ∈ B} := by
      ext B; simp only [mem_inter, mem_filter]
      exact ⟨fun hB => ⟨hB.2, hB.1.2⟩, fun hB => ⟨⟨hT hB.1, hB.2⟩, hB.1⟩⟩
    rw [this]; unfold cnt; ring
  have h1 := h.frame c e0
  simp_rw [e2] at h1
  rw [e1] at h1
  have e3 : ∑ z, (b * (cnt T z : ℤ) - (q ^ 3 + q ^ 2 + q + 1) * u) ^ 2
      = b ^ 2 * ∑ z, (cnt T z : ℤ) ^ 2 - 2 * b * (q ^ 3 + q ^ 2 + q + 1) * u * ∑ z, (cnt T z : ℤ)
        + ((q ^ 3 + q ^ 2 + q + 1) * u) ^ 2 * ∑ _z : X, 1 := by
    simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  have e4 : ∑ _z : X, (1 : ℤ) = (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul, h.cardX, mul_one]
  rw [e3, e4, h.sum_cnt_Q hT] at h1
  have h2 := h.DD_eq hT
  refine le_of_mul_le_mul_left ?_ hb0
  have h3 : ∑ z, (cnt T z : ℤ) ^ 2 = DD q T + (q ^ 2 + q + 1) * u ^ 2 + (q ^ 3 - 1) * u := by
    linarith
  rw [h3] at h1
  have h4 : b * (b * DD q T) - b * (b * ((q ^ 2 + q + 1) * u) - (q ^ 3 + q ^ 2 + q) * u ^ 2)
      = (b ^ 2 * (DD q T + (q ^ 2 + q + 1) * u ^ 2 + (q ^ 3 - 1) * u)
        - 2 * b * (q ^ 3 + q ^ 2 + q + 1) * u * (u * (q ^ 3 + q ^ 2 + q))
        + ((q ^ 3 + q ^ 2 + q + 1) * u) ^ 2 * (q ^ 4 + q ^ 3 + q ^ 2))
        - (q ^ 3 + q ^ 2 + q) * (b ^ 2 * u - b * u ^ 2) := by
    rw [hb]; ring
  linarith

/-- Spectral bound (1), second part: two different blocks have at most `2 n - 1` common points. -/
theorem inter_le (h : Cfg q 𝓑) {B C : Finset X} (hB : B ∈ 𝓑) (hC : C ∈ 𝓑) (hBC : B ≠ C) :
    (#(B ∩ C) : ℤ) ≤ 2 * (q ^ 2 + q + 1) - 1 := by
  have h1 := h.DD_le (T := {B, C}) (insert_subset_iff.2 ⟨hB, singleton_subset_iff.2 hC⟩)
  have e : DD q {B, C} = 2 * ((#(B ∩ C) : ℤ) - (q ^ 2 + q + 1)) := by
    rw [DD, sum_product, sum_pair hBC, sum_pair hBC, sum_pair hBC, D_comm q C B]
    simp only [D, ite_true, hBC, ite_false]; ring
  have hq := h.hqz
  rw [e, card_pair hBC] at h1
  have hb0 : (0 : ℤ) < (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q := by positivity
  have hk0 : (0 : ℤ) < (q : ℤ) ^ 3 + q ^ 2 + q := by positivity
  push_cast at h1
  have h2 : ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q) * (2 * ((#(B ∩ C) : ℤ) - (q ^ 2 + q + 1)))
      < ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q) * ((q ^ 2 + q + 1) * 2) := by linarith
  have h3 := lt_of_mul_lt_mul_left h2 hb0.le
  linarith [show (#(B ∩ C) : ℤ) + 1 ≤ 2 * (q ^ 2 + q + 1) by omega]

lemma sum_one_pairs (h : Cfg q 𝓑) : ∑ _p ∈ pairs X, (1 : ℤ)
    = ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2) * ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2 - 1) := by
  rw [sum_const, nsmul_eq_mul, mul_one, pairs, offDiag_card, card_univ,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, h.cardX]
  ring

/-- `2 F = v (n - 1)`. -/
lemma sum_f_pairs (h : Cfg q 𝓑) : ∑ p ∈ pairs X, f q 𝓑 p.1 p.2
    = ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2) * (q ^ 2 + q) := by
  rw [sum_pairs_eq (f q 𝓑)]
  simp_rw [h.sum_f]
  rw [sum_const, card_univ, nsmul_eq_mul, h.cardX]

/-- The allowance `B + P f` of a pair with excess `f`. -/
def allow (q : ℕ) (f : ℤ) : ℤ :=
  -(q : ℤ) ^ 3 - 3 * q ^ 2 + (2 * (q : ℤ) ^ 4 + 2 * q ^ 3 + 3 * q ^ 2 - 2 * q - 1) * f

/-- The signed count (2). -/
theorem signed_count (h : Cfg q 𝓑) :
    ∑ p ∈ pairs X, allow q (f q 𝓑 p.1 p.2) ≤ ∑ p ∈ pairs X, dd q 𝓑 p.1 p.2 := by
  have hq := h.hqz
  set n : ℤ := (q : ℤ) ^ 2 + q + 1 with hn
  have h1 := sum_pairs_Q 𝓑 fun r => D q r.1 r.2
  have t1 := h.sum_one_pairs
  have t2 := h.sum_f_pairs
  have s1 : ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ)
      = ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2) * (q ^ 3 + q ^ 2 + q + 1) ^ 2 := by
    rw [← sum_cnt_mul]
    simp_rw [h.deg_eq]
    rw [sum_const, card_univ, nsmul_eq_mul, h.cardX]; ring
  have s2 : ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1)
      = ∑ p ∈ pairs X, (f q 𝓑 p.1 p.2 + n) ^ 2 := by
    have := sum_pairs_Q 𝓑 fun _ => 1
    simp only [mul_one] at this
    rw [← this]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_const, card_product, nsmul_eq_mul]; unfold f; push_cast; ring
  have s3 : (2 * n + 1) * ∑ p ∈ pairs X, f q 𝓑 p.1 p.2 + n ^ 2 * ∑ _p ∈ pairs X, (1 : ℤ)
      ≤ ∑ p ∈ pairs X, (f q 𝓑 p.1 p.2 + n) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h0 := h.f_nonneg (mem_pairs.1 hp)
    have : f q 𝓑 p.1 p.2 ≤ f q 𝓑 p.1 p.2 ^ 2 := by
      rcases h0.eq_or_lt with h2 | h2
      · rw [← h2]; norm_num
      · nlinarith [show (1 : ℤ) ≤ f q 𝓑 p.1 p.2 from h2]
    nlinarith
  -- `∑ s D`
  have s4 : ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * D q r.1 r.2
      = ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1)
        - (n - 1) * ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ)
        - ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q) * ((q ^ 3 + q ^ 2 + q) * (q ^ 3 - 1)) := by
    have e1 : ∀ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * D q r.1 r.2
        = (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) - (n - 1) * (#(r.1 ∩ r.2) : ℤ)
          - if r.1 = r.2 then ((q : ℤ) ^ 3 + q ^ 2 + q) * (q ^ 3 - 1) else 0 := by
      intro r hr
      unfold D
      split_ifs with hrr
      · rw [hrr, inter_self, h.sizez (mem_product.1 hr).2, hn]; ring
      · rw [hn]; ring
    rw [sum_congr rfl e1, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_product (s := 𝓑)
      (f := fun r => if r.1 = r.2 then ((q : ℤ) ^ 3 + q ^ 2 + q) * (q ^ 3 - 1) else 0)]
    simp_rw [sum_ite_eq]
    rw [sum_ite_mem, inter_self, sum_const, nsmul_eq_mul, h.card_eq]
  have s5 : (n - 2) * ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * D q r.1 r.2
      ≤ ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) * D q r.1 r.2 := by
    rw [mul_sum]
    refine sum_le_sum fun r _ => ?_
    unfold D
    split_ifs
    · simp
    · set s : ℤ := (#(r.1 ∩ r.2) : ℤ) with hs
      have hs0 : 0 ≤ s := by positivity
      have h2 : 0 ≤ (s - n) * (s - n + 1) := by
        rcases le_or_gt 0 (s - n) with h3 | h3
        · positivity
        · exact mul_nonneg_of_nonpos_of_nonpos h3.le (by have : s - n + 1 ≤ 0 := h3
                                                         linarith)
      have h3 := mul_nonneg hs0 h2
      rw [← hn]
      nlinarith
  have hn2 : 0 ≤ n - 2 := by rw [hn]; nlinarith
  have s6 := mul_le_mul_of_nonneg_left s3 hn2
  rw [t1, t2] at s6
  rw [s4, s1, s2] at s5
  have e2 : ∑ p ∈ pairs X, dd q 𝓑 p.1 p.2 = ∑ p ∈ pairs X,
      ∑ r ∈ Q 𝓑 p.1 p.2 ×ˢ Q 𝓑 p.1 p.2, D q r.1 r.2 := rfl
  have e3 : ∑ p ∈ pairs X, allow q (f q 𝓑 p.1 p.2)
      = (-(q : ℤ) ^ 3 - 3 * q ^ 2) * ∑ _p ∈ pairs X, (1 : ℤ)
        + (2 * (q : ℤ) ^ 4 + 2 * q ^ 3 + 3 * q ^ 2 - 2 * q - 1)
          * ∑ p ∈ pairs X, f q 𝓑 p.1 p.2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by unfold allow; ring
  rw [e2, h1, e3, t1, t2]
  refine le_trans (le_of_eq ?_) ((sub_le_sub_right s6 ((n - 2) *
    ((n - 1) * (((q : ℤ) ^ 4 + q ^ 3 + q ^ 2) * (q ^ 3 + q ^ 2 + q + 1) ^ 2)
        + ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q) * ((q ^ 3 + q ^ 2 + q) * (q ^ 3 - 1))))).trans
      (le_trans (le_of_eq ?_) s5))
  · rw [hn]; ring
  · ring

end Cfg

end LineDeletion
