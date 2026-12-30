/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 3 of PROOF.md: tight pairs with `d_p > B` (sources), the selected set `S`, the omissions,
the bounds for `X` and `t`, and the table for `q = 3`.
-/
import LineDeletion.Forms

set_option linter.unusedSectionVars false

namespace LineDeletion

open Finset

/-! ### Sums of squares with a cap -/

section Tail

variable {X : Type*} [DecidableEq X] {T : Finset X} {g : X → ℤ}

lemma tail_cap {c : ℤ} (h0 : ∀ u ∈ T, 0 ≤ g u) (hc : ∀ u ∈ T, g u ≤ c) :
    ∑ u ∈ T, g u ^ 2 ≤ c * ∑ u ∈ T, g u := by
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [sq]; exact mul_le_mul_of_nonneg_right (hc u hu) (h0 u hu)

lemma tail_sq (h0 : ∀ u ∈ T, 0 ≤ g u) : ∑ u ∈ T, g u ^ 2 ≤ (∑ u ∈ T, g u) ^ 2 := by
  rw [sq (∑ u ∈ T, g u)]
  exact tail_cap h0 fun u hu => single_le_sum h0 hu

/-- With `t` positive terms of sum `s`, the square sum is at most `(s - t + 1) ^ 2 + t - 1`. -/
lemma tail_pos (h0 : ∀ u ∈ T, 0 ≤ g u) :
    ∑ u ∈ T, g u ^ 2 ≤ (∑ u ∈ T, g u - #{u ∈ T | 0 < g u} + 1) ^ 2 + #{u ∈ T | 0 < g u} - 1 := by
  set t : ℤ := (#{u ∈ T | 0 < g u} : ℤ) with ht
  set s := ∑ u ∈ T, g u with hs
  have h1 : ∑ u ∈ T, (if 0 < g u then (1 : ℤ) else 0) = t := by
    rw [ht, card_filter]; push_cast; rfl
  have h2 : ∀ u ∈ T, 0 ≤ g u - if 0 < g u then (1 : ℤ) else 0 := by
    intro u hu; have := h0 u hu; split_ifs <;> omega
  have h3 : ∀ u ∈ T, (g u - if 0 < g u then (1 : ℤ) else 0) ≤ s - t := by
    intro u hu
    have := single_le_sum h2 hu
    rwa [sum_sub_distrib, h1] at this
  have h4 : ∑ u ∈ T, g u ^ 2
      ≤ ∑ u ∈ T, ((s - t + 2) * g u - (s - t + 1) * if 0 < g u then (1 : ℤ) else 0) := by
    refine sum_le_sum fun u hu => ?_
    have h5 := h3 u hu
    have h6 := h0 u hu
    split_ifs at h5 ⊢ with h7
    · nlinarith [mul_nonneg (show 0 ≤ g u - 1 by omega) (show 0 ≤ s - t + 1 - g u by omega)]
    · have : g u = 0 := by omega
      rw [this]; norm_num
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1] at h4
  refine h4.trans (le_of_eq ?_)
  rw [← hs]; ring

/-- With sum `s` and cap `c`, `c ≤ s ≤ 2 c`, the square sum is at most `c ^ 2 + (s - c) ^ 2`. -/
lemma tail_two {c : ℤ} (h0 : ∀ u ∈ T, 0 ≤ g u) (hc : ∀ u ∈ T, g u ≤ c) (hT : T.Nonempty)
    (_h1 : c ≤ ∑ u ∈ T, g u) (h2 : ∑ u ∈ T, g u ≤ 2 * c) :
    ∑ u ∈ T, g u ^ 2 ≤ c ^ 2 + (∑ u ∈ T, g u - c) ^ 2 := by
  obtain ⟨m, hm, hmax⟩ := exists_max_image T g hT
  set s := ∑ u ∈ T, g u with hs
  have hs0 : 0 ≤ s := sum_nonneg h0
  rcases le_total s (2 * g m) with h3 | h3
  · have h4 := tail_sq (T := T.erase m) (g := g) fun u hu => h0 u (mem_of_mem_erase hu)
    have h5 := add_sum_erase T g hm
    have h6 := add_sum_erase T (fun u => g u ^ 2) hm
    rw [← hs] at h5
    have h7 : ∑ u ∈ T.erase m, g u = s - g m := by linarith
    rw [h7] at h4
    have h8 := hc m hm
    nlinarith [mul_nonneg (show 0 ≤ c - g m by linarith) (show 0 ≤ c + g m - s by linarith)]
  · have h4 := tail_cap h0 hmax
    rw [← hs] at h4
    nlinarith [mul_le_mul_of_nonneg_right h3 hs0, sq_nonneg (s - 2 * c)]

end Tail

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The selected set `S` of a tight pair: `q + 1` points with the largest excesses, among them the
two endpoints. -/
structure Sel (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) (S : Finset X) : Prop where
  ne : x ≠ y
  tight : f q 𝓑 x y = 0
  left : x ∈ S
  right : y ∈ S
  card : #S = q + 1
  top : ∀ z ∈ S, ∀ u ∉ S, g q 𝓑 x y u ≤ g q 𝓑 x y z

/-- The omission `a_z = q ^ 2 - g_z`. -/
def om (q : ℕ) (𝓑 : Finset (Finset X)) (x y z : X) : ℤ := q ^ 2 - g q 𝓑 x y z

/-- The total omission `X` on the selected set. -/
def XX (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) (S : Finset X) : ℤ := ∑ z ∈ S, om q 𝓑 x y z

/-- The points outside `S` with positive excess; `t` is their number. -/
def TT (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) (S : Finset X) : Finset X :=
  {u ∈ Sᶜ | 0 < g q 𝓑 x y u}

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- A selected set exists. -/
lemma exists_sel (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    ∃ S, Sel q 𝓑 x y S := by
  have hq := h.hq
  set P : Finset (Finset X) := {S ∈ powersetCard (q + 1) univ | x ∈ S ∧ y ∈ S} with hP
  have hne : P.Nonempty := by
    obtain ⟨S, h1, -, h2⟩ := exists_subsuperset_card_eq (subset_univ ({x, y} : Finset X))
      (n := q + 1) (by rw [card_pair hxy]; omega) (by
        rw [card_univ, h.hX]
        have : q ≤ q ^ 4 := Nat.le_self_pow (by norm_num) q
        have : 0 < q ^ 2 := by positivity
        omega)
    exact ⟨S, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h2⟩, h1 (by simp), h1 (by simp)⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image P (fun S => ∑ z ∈ S, g q 𝓑 x y z) hne
  obtain ⟨hS, hx, hy⟩ := mem_filter.1 hS
  have hc := (mem_powersetCard.1 hS).2
  refine ⟨S, hxy, ht, hx, hy, hc, fun z hz u hu => ?_⟩
  by_contra! hcon
  have h1 := g_le q 𝓑 x y u
  have hzx : z ≠ x := by rintro rfl; rw [g_left] at hcon; linarith
  have hzy : z ≠ y := by rintro rfl; rw [g_right] at hcon; linarith
  have hu' : u ∉ S.erase z := fun h => hu (mem_of_mem_erase h)
  have h2 := hmax (insert u (S.erase z)) (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by
    rw [card_insert_of_notMem hu', card_erase_add_one hz, hc]⟩,
    mem_insert_of_mem (mem_erase.2 ⟨hzx.symm, hx⟩),
    mem_insert_of_mem (mem_erase.2 ⟨hzy.symm, hy⟩)⟩)
  rw [sum_insert hu', ← add_sum_erase _ _ hz] at h2
  linarith

/-- Equation (3): `d_p = ∑ g_z ^ 2 - q ^ 3 n` for a tight pair. -/
lemma dd_tight (h : Cfg q 𝓑) {x y : X} (ht : f q 𝓑 x y = 0) :
    dd q 𝓑 x y = ∑ z, g q 𝓑 x y z ^ 2 - q ^ 3 * (q ^ 2 + q + 1) := by
  have h1 : (#(Q 𝓑 x y) : ℤ) = q ^ 2 + q + 1 := by unfold f at ht; linarith
  have h2 := h.sum_g x y
  rw [ht] at h2
  have h3 : ∑ z, (cnt (Q 𝓑 x y) z : ℤ) ^ 2 = ∑ z, g q 𝓑 x y z ^ 2
      + 2 * (q + 1) * ∑ z, g q 𝓑 x y z + ((q : ℤ) + 1) ^ 2 * ∑ _z : X, 1 := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by unfold g; ring
  have h4 : ∑ _z : X, (1 : ℤ) = (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul, h.cardX, mul_one]
  rw [dd, h.DD_eq (Q_sub 𝓑 x y), h3, h2, h4, h1]
  ring

variable {x y : X} {S : Finset X}

omit [Fintype X] in
lemma om_nonneg (ht : f q 𝓑 x y = 0) (z : X) : 0 ≤ om q 𝓑 x y z := by
  have := g_le q 𝓑 x y z
  unfold om; linarith

omit [Fintype X] in
lemma om_left (ht : f q 𝓑 x y = 0) : om q 𝓑 x y x = 0 := by unfold om; rw [g_left, ht]; ring

omit [Fintype X] in
lemma om_right (ht : f q 𝓑 x y = 0) : om q 𝓑 x y y = 0 := by unfold om; rw [g_right, ht]; ring

omit [Fintype X] in
/-- A point is on `n - a_z` of the blocks through the pair. -/
lemma cnt_om (q : ℕ) (𝓑 : Finset (Finset X)) (x y z : X) :
    (cnt (Q 𝓑 x y) z : ℤ) = q ^ 2 + q + 1 - om q 𝓑 x y z := by unfold om g; ring

lemma XX_nonneg (hS : Sel q 𝓑 x y S) : 0 ≤ XX q 𝓑 x y S :=
  sum_nonneg fun z _ => om_nonneg hS.tight z

lemma om_le_XX (hS : Sel q 𝓑 x y S) {z : X} (hz : z ∈ S) : om q 𝓑 x y z ≤ XX q 𝓑 x y S :=
  single_le_sum (f := fun z => om q 𝓑 x y z) (fun z _ => om_nonneg hS.tight z) hz

/-- The tail outside `S` has sum `q + X`. -/
lemma sum_tail (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) :
    ∑ u ∈ Sᶜ, g q 𝓑 x y u = q + XX q 𝓑 x y S := by
  have h1 := h.sum_g x y
  rw [hS.tight, ← sum_add_sum_compl S] at h1
  have h2 : XX q 𝓑 x y S = (q + 1) * q ^ 2 - ∑ z ∈ S, g q 𝓑 x y z := by
    unfold XX om; rw [sum_sub_distrib, sum_const, hS.card, nsmul_eq_mul]; push_cast; ring
  rw [h2]; linarith

/-- `Δ = A - d_p`. -/
lemma loss_eq (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) :
    (q : ℤ) ^ 2 - q ^ 3 - dd q 𝓑 x y = q ^ 2 + 2 * q ^ 2 * XX q 𝓑 x y S
      - ∑ z ∈ S, om q 𝓑 x y z ^ 2 - ∑ u ∈ Sᶜ, g q 𝓑 x y u ^ 2 := by
  have h1 := h.dd_tight hS.tight
  rw [← sum_add_sum_compl S] at h1
  have h2 : ∑ z ∈ S, g q 𝓑 x y z ^ 2 = (q + 1) * q ^ 4 - 2 * q ^ 2 * XX q 𝓑 x y S
      + ∑ z ∈ S, om q 𝓑 x y z ^ 2 := by
    have e : ((q : ℤ) + 1) * q ^ 4 = ∑ _z ∈ S, (q : ℤ) ^ 4 := by
      rw [sum_const, hS.card, nsmul_eq_mul]; push_cast; ring
    rw [e, XX, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by unfold om; ring
  rw [h1, h2]; ring

lemma tail_nonneg (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) : ∀ u ∈ Sᶜ, 0 ≤ g q 𝓑 x y u :=
  fun u _ => h.g_nonneg hS.ne u

lemma card_TT_le (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) :
    (#(TT q 𝓑 x y S) : ℤ) ≤ q + XX q 𝓑 x y S := by
  rw [← h.sum_tail hS, TT, card_filter]
  push_cast
  refine sum_le_sum fun u hu => ?_
  have := h.tail_nonneg hS u hu
  split_ifs <;> omega

/-- Inequality (4). -/
lemma loss_ge (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) :
    2 * XX q 𝓑 x y S * (q ^ 2 - q - XX q 𝓑 x y S) ≤ (q : ℤ) ^ 2 - q ^ 3 - dd q 𝓑 x y := by
  have h1 := tail_sq (h.tail_nonneg hS)
  have h2 := tail_sq (T := S) (g := fun z => om q 𝓑 x y z) fun z _ => om_nonneg hS.tight z
  rw [h.sum_tail hS] at h1
  change _ ≤ XX q 𝓑 x y S ^ 2 at h2
  rw [h.loss_eq hS]
  nlinarith

/-- `X ≤ 3` for a source, if `q ≥ 4`. -/
lemma XX_le_big (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) (hq4 : 4 ≤ q)
    (hd : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y) : XX q 𝓑 x y S ≤ 3 := by
  have hq : (4 : ℤ) ≤ q := by exact_mod_cast hq4
  have h0 := XX_nonneg hS
  set N := XX q 𝓑 x y S with hN
  -- `X < q + 3`
  have h1 : N < q + 3 := by
    obtain ⟨m, hm, hmin⟩ := exists_min_image S (fun z => g q 𝓑 x y z) ⟨x, hS.left⟩
    have h2 := tail_cap (c := g q 𝓑 x y m) (h.tail_nonneg hS)
      fun u hu => hS.top m hm u (mem_compl.1 hu)
    have h3 := tail_cap (T := S) (g := fun z => om q 𝓑 x y z) (c := om q 𝓑 x y m)
      (fun z _ => om_nonneg hS.tight z) fun z hz => by
        have := hmin z hz
        unfold om; linarith
    rw [h.sum_tail hS] at h2
    change _ ≤ om q 𝓑 x y m * XX q 𝓑 x y S at h3
    have h4 := h.loss_eq hS
    rw [← hN] at h2 h3 h4
    have h5 : om q 𝓑 x y m = q ^ 2 - g q 𝓑 x y m := rfl
    rw [h5] at h3
    have h6 : (q : ℤ) ^ 2 * N < q ^ 2 * 3 + g q 𝓑 x y m * q := by linarith
    have h7 := g_le q 𝓑 x y m
    rw [hS.tight, add_zero] at h7
    have h8 := mul_le_mul_of_nonneg_right h7 (show (0 : ℤ) ≤ q by linarith)
    have h9 : (q : ℤ) ^ 2 * N < q ^ 2 * (q + 3) := by linarith
    exact lt_of_mul_lt_mul_left h9 (by positivity)
  by_contra! hcon
  have h2 := h.loss_ge hS
  rw [← hN] at h2
  have h3 : 2 * N * (q ^ 2 - q - N) < 4 * q ^ 2 := by linarith
  have h4 := mul_nonneg (show 0 ≤ N - 4 by linarith) (show 0 ≤ (q : ℤ) + 2 - N by linarith)
  have h5 := mul_nonneg (show 0 ≤ N - 4 by linarith)
    (show (0 : ℤ) ≤ q ^ 2 - 2 * q - 6 by nlinarith)
  have h6 := mul_nonneg (show (0 : ℤ) ≤ q - 4 by linarith) (show (0 : ℤ) ≤ q + 2 by linarith)
  linarith

/-- The numbers of the table for `q = 3`. -/
lemma table_three {a b T₂ t : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) (hts : t ≤ 3 + (a + b))
    (p1 : T₂ ≤ (3 + (a + b) - t + 1) ^ 2 + t - 1) (p2 : T₂ ≤ (9 - b) * (3 + (a + b)))
    (p3 : T₂ ≤ (3 + (a + b)) ^ 2)
    (p4 : 9 - b ≤ 3 + (a + b) → 3 + (a + b) ≤ 2 * (9 - b) →
      T₂ ≤ (9 - b) ^ 2 + (3 + (a + b) - (9 - b)) ^ 2)
    (hs : 9 + 18 * (a + b) - (a ^ 2 + b ^ 2) - T₂ < 36) :
    a + b ≤ 4 ∧ t ≤ 4 ∧ t + (a + b) ≤ 7 ∧
      ((a = 0 ∧ b = 0) ∨
      ((a = 1 ∨ b = 1) ∧ 10 ≤ 9 + 18 * (a + b) - (a ^ 2 + b ^ 2) - T₂) ∨
      ((a = 2 ∨ a = 0) ∧ b = 2 ∧ 16 ≤ 9 + 18 * (a + b) - (a ^ 2 + b ^ 2) - T₂) ∨
      (a = 0 ∧ b = 3 ∧ t ≤ 2 ∧ 18 ≤ 9 + 18 * (a + b) - (a ^ 2 + b ^ 2) - T₂)) := by
  have h1 : a + b ≤ 5 := by
    by_contra! hcon
    nlinarith [mul_nonneg ha (show 0 ≤ b - a by linarith)]
  have hb : b ≤ 5 := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha5 : a ≤ 5 := by linarith
  have ht8 : t ≤ 8 := by linarith
  interval_cases b <;> interval_cases a <;> first
    | omega
    | (interval_cases t <;> omega)

/-- The table for `q = 3`. The loss `Δ` is `-18 - d_p`. -/
lemma src_three (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) (hq3 : q = 3) (hd : -54 < dd q 𝓑 x y)
    {w : X} (hw : w ∈ S) (hw0 : 0 < om q 𝓑 x y w)
    (hmin : ∀ z ∈ S, om q 𝓑 x y z = 0 ∨ om q 𝓑 x y w ≤ om q 𝓑 x y z) :
    XX q 𝓑 x y S ≤ 4 ∧ (#(TT q 𝓑 x y S) : ℤ) ≤ 4 ∧ #(TT q 𝓑 x y S) + XX q 𝓑 x y S ≤ 7 ∧
      ((om q 𝓑 x y w = 1 ∧ dd q 𝓑 x y ≤ -28) ∨ (om q 𝓑 x y w = 2 ∧ dd q 𝓑 x y ≤ -34) ∨
        (om q 𝓑 x y w = 3 ∧ XX q 𝓑 x y S = 3 ∧ (#(TT q 𝓑 x y S) : ℤ) ≤ 2 ∧
          dd q 𝓑 x y ≤ -36)) := by
  have hq : (q : ℤ) = 3 := by exact_mod_cast hq3
  have hyx : y ∈ S.erase x := mem_erase.2 ⟨hS.ne.symm, hS.right⟩
  -- the two other selected points
  obtain ⟨c, d, hcd, hE⟩ : ∃ c d, c ≠ d ∧ (S.erase x).erase y = {c, d} := by
    rw [← card_eq_two, card_erase_of_mem hyx, card_erase_of_mem hS.left, hS.card, hq3]
  have hsum : ∀ F : X → ℤ, ∑ z ∈ S, F z = F x + F y + (F c + F d) := fun F => by
    rw [← add_sum_erase _ _ hS.left, ← add_sum_erase _ _ hyx, hE, sum_pair hcd]; ring
  have hmem : ∀ z ∈ S, z = x ∨ z = y ∨ z = c ∨ z = d := by
    intro z hz
    by_cases h1 : z = x
    · exact Or.inl h1
    by_cases h2 : z = y
    · exact Or.inr (Or.inl h2)
    have : z ∈ (S.erase x).erase y := mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hz⟩⟩
    rw [hE, mem_insert, mem_singleton] at this
    tauto
  have hcS : c ∈ S := mem_of_mem_erase (mem_of_mem_erase (hE ▸ mem_insert_self c {d}))
  have hdS : d ∈ S := mem_of_mem_erase (mem_of_mem_erase
    (hE ▸ mem_insert_of_mem (mem_singleton_self d)))
  have hx0 := om_left hS.tight
  have hy0 := om_right hS.tight
  -- the table for an ordered pair of omissions
  have key : ∀ c d : X, c ∈ S → d ∈ S → om q 𝓑 x y c ≤ om q 𝓑 x y d →
      XX q 𝓑 x y S = om q 𝓑 x y c + om q 𝓑 x y d →
      ∑ z ∈ S, om q 𝓑 x y z ^ 2 = om q 𝓑 x y c ^ 2 + om q 𝓑 x y d ^ 2 →
      (w = c ∨ w = d) →
      XX q 𝓑 x y S ≤ 4 ∧ (#(TT q 𝓑 x y S) : ℤ) ≤ 4 ∧ #(TT q 𝓑 x y S) + XX q 𝓑 x y S ≤ 7 ∧
      ((om q 𝓑 x y w = 1 ∧ dd q 𝓑 x y ≤ -28) ∨ (om q 𝓑 x y w = 2 ∧ dd q 𝓑 x y ≤ -34) ∨
        (om q 𝓑 x y w = 3 ∧ XX q 𝓑 x y S = 3 ∧ (#(TT q 𝓑 x y S) : ℤ) ≤ 2 ∧
          dd q 𝓑 x y ≤ -36)) := by
    intro c d hcS hdS hle h1 h2 hwcd
    have hl := h.loss_eq hS
    have ht := h.card_TT_le hS
    have hs := h.sum_tail hS
    have hc0 := om_nonneg hS.tight c
    have hcap : ∀ u ∈ Sᶜ, g q 𝓑 x y u ≤ 9 - om q 𝓑 x y d := fun u hu => by
      have := hS.top d hdS u (mem_compl.1 hu)
      unfold om; rw [hq]; linarith
    have p1 := tail_pos (h.tail_nonneg hS)
    have p2 := tail_cap (h.tail_nonneg hS) hcap
    have p3 := tail_sq (h.tail_nonneg hS)
    have p4 := tail_two (h.tail_nonneg hS) hcap
    change _ ≤ (_ - (#(TT q 𝓑 x y S) : ℤ) + 1) ^ 2 + (#(TT q 𝓑 x y S) : ℤ) - 1 at p1
    rw [hs, hq, h1] at p1 p2 p3 p4
    rw [hq, h1] at ht
    rw [h2, hq, h1] at hl
    have hne : (Sᶜ).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty.1 hcon, sum_empty, hq, h1] at hs
      linarith
    obtain ⟨r1, r2, r3, r4⟩ := table_three hc0 hle (by positivity) ht p1 p2 p3 (p4 hne)
      (by linarith)
    have m1 := hmin c hcS
    have m2 := hmin d hdS
    rw [h1]
    refine ⟨r1, r2, r3, ?_⟩
    rcases hwcd with rfl | rfl <;> omega
  have hX : XX q 𝓑 x y S = om q 𝓑 x y c + om q 𝓑 x y d := by
    unfold XX; rw [hsum, hx0, hy0]; ring
  have hX2 : ∑ z ∈ S, om q 𝓑 x y z ^ 2 = om q 𝓑 x y c ^ 2 + om q 𝓑 x y d ^ 2 := by
    rw [hsum fun z => om q 𝓑 x y z ^ 2, hx0, hy0]; ring
  have hwcd : w = c ∨ w = d := by
    rcases hmem w hw with rfl | rfl | h1 | h1
    · rw [hx0] at hw0; exact absurd hw0 (lt_irrefl _)
    · rw [hy0] at hw0; exact absurd hw0 (lt_irrefl _)
    · exact Or.inl h1
    · exact Or.inr h1
  rcases le_total (om q 𝓑 x y c) (om q 𝓑 x y d) with hle | hle
  · exact key c d hcS hdS hle hX hX2 hwcd
  · exact key d c hdS hcS hle (by rw [hX]; ring) (by rw [hX2]; ring) hwcd.symm

end Cfg

end LineDeletion
