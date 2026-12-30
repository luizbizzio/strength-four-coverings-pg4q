/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Sections 1 and 3 of PROOF.md: definitions, regularity and the two sums of excesses.
With `q ≥ 3`: `l = q + 1`, `n = q ^ 2 + q + 1`, `k = q ^ 3 + q ^ 2 + q`, `v = q k`, `b = v + q`.
-/
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LineDeletion

open Finset

variable {X : Type*} [DecidableEq X]

/-- The number of members of `𝓠` that contain the point `z`. -/
def cnt (𝓠 : Finset (Finset X)) (z : X) : ℕ := #{B ∈ 𝓠 | z ∈ B}

/-- The blocks that contain both `x` and `y`: the set `I_p` of PROOF.md, for `p = xy`. -/
def Q (𝓑 : Finset (Finset X)) (x y : X) : Finset (Finset X) := {B ∈ 𝓑 | x ∈ B ∧ y ∈ B}

/-- The blocks that contain `S`. -/
def through (𝓑 : Finset (Finset X)) (S : Finset X) : Finset (Finset X) := {B ∈ 𝓑 | S ⊆ B}

/-- `f_{xy} = |I_{xy}| - n`. -/
def f (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℤ := (#(Q 𝓑 x y) : ℤ) - (q ^ 2 + q + 1)

/-- `g_z = |I_{xy} ∩ I_z| - l`, for every point `z`, also for `x` and `y`. -/
def g (q : ℕ) (𝓑 : Finset (Finset X)) (x y z : X) : ℤ := (cnt (Q 𝓑 x y) z : ℤ) - (q + 1)

/-- The assumption for the contradiction: a covering of the 4-subsets with at most
`q ^ 4 + q ^ 3 + q ^ 2 + q` blocks. -/
structure Cfg [Fintype X] (q : ℕ) (𝓑 : Finset (Finset X)) : Prop where
  hq : 3 ≤ q
  hX : Fintype.card X = q ^ 4 + q ^ 3 + q ^ 2
  size : ∀ B ∈ 𝓑, #B = q ^ 3 + q ^ 2 + q
  cover : ∀ T : Finset X, #T = 4 → ∃ B ∈ 𝓑, T ⊆ B
  few : #𝓑 ≤ q ^ 4 + q ^ 3 + q ^ 2 + q

lemma sum_cnt (𝓠 : Finset (Finset X)) (A : Finset X) :
    ∑ z ∈ A, cnt 𝓠 z = ∑ B ∈ 𝓠, #(A ∩ B) := by
  simp_rw [cnt, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← card_filter, filter_mem_eq_inter]

lemma mem_Q {𝓑 : Finset (Finset X)} {x y : X} {B : Finset X} :
    B ∈ Q 𝓑 x y ↔ B ∈ 𝓑 ∧ x ∈ B ∧ y ∈ B := by simp [Q]

lemma mem_through {𝓑 : Finset (Finset X)} {S B : Finset X} :
    B ∈ through 𝓑 S ↔ B ∈ 𝓑 ∧ S ⊆ B := by simp [through]

lemma Q_sub (𝓑 : Finset (Finset X)) (x y : X) : Q 𝓑 x y ⊆ 𝓑 := filter_subset _ _

lemma through_sub (𝓑 : Finset (Finset X)) (S : Finset X) : through 𝓑 S ⊆ 𝓑 := filter_subset _ _

lemma Q_comm (𝓑 : Finset (Finset X)) (x y : X) : Q 𝓑 x y = Q 𝓑 y x := by
  ext B; simp only [mem_Q]; tauto

lemma f_comm (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : f q 𝓑 x y = f q 𝓑 y x := by
  simp only [f, Q_comm 𝓑 x y]

lemma g_comm (q : ℕ) (𝓑 : Finset (Finset X)) (x y z : X) : g q 𝓑 x y z = g q 𝓑 y x z := by
  simp only [g, Q_comm 𝓑 x y]

lemma cnt_mono {𝓠 𝓠' : Finset (Finset X)} (h : 𝓠 ⊆ 𝓠') (z : X) : cnt 𝓠 z ≤ cnt 𝓠' z :=
  card_le_card (filter_subset_filter _ h)

lemma cnt_le_card (𝓠 : Finset (Finset X)) (z : X) : cnt 𝓠 z ≤ #𝓠 := card_filter_le _ _

lemma cnt_eq_card {𝓠 : Finset (Finset X)} {z : X} (h : ∀ B ∈ 𝓠, z ∈ B) : cnt 𝓠 z = #𝓠 := by
  rw [cnt, filter_true_of_mem h]

lemma cnt_Q_left (𝓑 : Finset (Finset X)) (x y : X) : cnt (Q 𝓑 x y) x = #(Q 𝓑 x y) :=
  cnt_eq_card fun _ hB => (mem_Q.1 hB).2.1

lemma cnt_Q_right (𝓑 : Finset (Finset X)) (x y : X) : cnt (Q 𝓑 x y) y = #(Q 𝓑 x y) :=
  cnt_eq_card fun _ hB => (mem_Q.1 hB).2.2

/-- The number of blocks through three points, seen from two of the pairs. -/
lemma cnt_Q_swap (𝓑 : Finset (Finset X)) (x y z : X) : cnt (Q 𝓑 x y) z = cnt (Q 𝓑 x z) y := by
  unfold cnt; congr 1; ext B; simp only [mem_filter, mem_Q]; tauto

lemma cnt_Q_rot (𝓑 : Finset (Finset X)) (x y z : X) : cnt (Q 𝓑 x y) z = cnt (Q 𝓑 z y) x := by
  unfold cnt; congr 1; ext B; simp only [mem_filter, mem_Q]; tauto

lemma Q_eq_through (𝓑 : Finset (Finset X)) (x y : X) : Q 𝓑 x y = through 𝓑 {x, y} := by
  ext B; simp [mem_Q, mem_through, insert_subset_iff]

lemma cnt_through (𝓑 : Finset (Finset X)) (S : Finset X) (z : X) :
    cnt (through 𝓑 S) z = #(through 𝓑 (insert z S)) := by
  unfold cnt; congr 1; ext B; simp only [mem_filter, mem_through, insert_subset_iff]; tauto

lemma cnt_eq_through (𝓑 : Finset (Finset X)) (z : X) : cnt 𝓑 z = #(through 𝓑 {z}) := by
  unfold cnt through; congr 1; ext B; simp

lemma cnt_eq_card_Q (𝓑 : Finset (Finset X)) (x y : X) :
    cnt {B ∈ 𝓑 | x ∈ B} y = #(Q 𝓑 x y) := by
  rw [cnt, filter_filter, Q]

/-- `g_z ≤ q ^ 2 + f_p`. -/
lemma g_le (q : ℕ) (𝓑 : Finset (Finset X)) (x y z : X) : g q 𝓑 x y z ≤ q ^ 2 + f q 𝓑 x y := by
  have := cnt_le_card (Q 𝓑 x y) z
  unfold g f; linarith [(Nat.cast_le (α := ℤ)).2 this]

lemma g_left (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) :
    g q 𝓑 x y x = q ^ 2 + f q 𝓑 x y := by unfold g f; rw [cnt_Q_left]; ring

lemma g_right (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) :
    g q 𝓑 x y y = q ^ 2 + f q 𝓑 x y := by unfold g f; rw [cnt_Q_right]; ring

variable [Fintype X]

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

omit [DecidableEq X] in
lemma hqz (h : Cfg q 𝓑) : (3 : ℤ) ≤ q := by exact_mod_cast h.hq

omit [DecidableEq X] in
lemma sizez (h : Cfg q 𝓑) {B : Finset X} (hB : B ∈ 𝓑) :
    (#B : ℤ) = (q : ℤ) ^ 3 + q ^ 2 + q := by
  rw [h.size B hB]; push_cast; ring

omit [DecidableEq X] in
lemma cardX (h : Cfg q 𝓑) : ((Fintype.card X : ℕ) : ℤ) = (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 := by
  rw [h.hX]; push_cast; ring

omit [DecidableEq X] in
lemma cover_le (h : Cfg q 𝓑) {T : Finset X} (hT : #T ≤ 4) : ∃ B ∈ 𝓑, T ⊆ B := by
  have h1 : 4 ≤ Fintype.card X := by
    rw [h.hX]
    have h2 := h.hq
    have h3 : 3 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h2 2
    omega
  obtain ⟨T', hT', -, hc⟩ := exists_subsuperset_card_eq (subset_univ T) hT (by rwa [card_univ])
  obtain ⟨B, hB, hB'⟩ := h.cover T' hc
  exact ⟨B, hB, hT'.trans hB'⟩

/-- Any four points, equal or not, lie in a block. -/
lemma cover4 (h : Cfg q 𝓑) (x y z w : X) : ∃ B ∈ 𝓑, x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ w ∈ B := by
  obtain ⟨B, hB, hT⟩ := h.cover_le (T := {x, y, z, w}) card_le_four
  exact ⟨B, hB, hT (by simp), hT (by simp), hT (by simp), hT (by simp)⟩

/-- Extensions of `S` by one point. -/
lemma ext_step (h : Cfg q 𝓑) (S : Finset X) (c : ℤ)
    (hc : ∀ w ∉ S, c ≤ #(through 𝓑 (insert w S))) :
    ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2 - #S) * c
      ≤ #(through 𝓑 S) * ((q : ℤ) ^ 3 + q ^ 2 + q - #S) := by
  have h1 : ∑ w ∈ univ \ S, (cnt (through 𝓑 S) w : ℤ)
      = #(through 𝓑 S) * ((q : ℤ) ^ 3 + q ^ 2 + q - #S) := by
    rw [← Nat.cast_sum, sum_cnt, Nat.cast_sum, ← nsmul_eq_mul]
    refine sum_eq_card_nsmul fun B hB => ?_
    obtain ⟨hB, hS⟩ := mem_through.1 hB
    have e : (univ \ S) ∩ B = B \ S := by ext z; simp only [mem_inter, mem_sdiff, mem_univ]; tauto
    have h2 := card_sdiff_add_card_eq_card hS
    have h3 := h.sizez hB
    rw [e, ← h3, ← h2]; push_cast; ring
  have h4 : ((#(univ \ S) : ℕ) : ℤ) = (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 - #S := by
    have h5 := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at h5
    rw [← h.cardX, ← h5]; push_cast; ring
  rw [← h1, ← h4, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun w hw => ?_
  rw [cnt_through]
  exact hc w (mem_sdiff.1 hw).2

/-- Three points lie in at least `q + 1` blocks. -/
lemma triple_ge (h : Cfg q 𝓑) {S : Finset X} (hS : #S = 3) :
    (q : ℤ) + 1 ≤ #(through 𝓑 S) := by
  have h1 := h.ext_step S 1 fun w hw => by
    obtain ⟨B, hB, hT⟩ := h.cover_le (T := insert w S) (by rw [card_insert_of_notMem hw, hS])
    have : 0 < #(through 𝓑 (insert w S)) := card_pos.2 ⟨B, mem_through.2 ⟨hB, hT⟩⟩
    exact_mod_cast this
  have hq := h.hqz
  rw [hS] at h1
  push_cast at h1
  by_contra hc
  have h2 : (#(through 𝓑 S) : ℤ) ≤ q := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ (q : ℤ) ^ 3 + q ^ 2 + q - 3 by nlinarith)
  nlinarith

/-- Two points lie in at least `n = q ^ 2 + q + 1` blocks. -/
lemma pair_ge (h : Cfg q 𝓑) {S : Finset X} (hS : #S = 2) :
    (q : ℤ) ^ 2 + q + 1 ≤ #(through 𝓑 S) := by
  have h1 := h.ext_step S (q + 1) fun w hw => h.triple_ge (by rw [card_insert_of_notMem hw, hS])
  have hq := h.hqz
  rw [hS] at h1
  push_cast at h1
  by_contra hc
  have h2 : (#(through 𝓑 S) : ℤ) ≤ (q : ℤ) ^ 2 + q := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ (q : ℤ) ^ 3 + q ^ 2 + q - 2 by nlinarith)
  nlinarith

/-- A point lies in at least `r = k + 1` blocks. -/
lemma deg_ge (h : Cfg q 𝓑) (x : X) : (q : ℤ) ^ 3 + q ^ 2 + q + 1 ≤ cnt 𝓑 x := by
  have h1 := h.ext_step {x} ((q : ℤ) ^ 2 + q + 1) fun w hw =>
    h.pair_ge (by rw [card_insert_of_notMem hw, card_singleton])
  have hq := h.hqz
  rw [card_singleton, ← cnt_eq_through] at h1
  push_cast at h1
  by_contra hc
  have h2 : (cnt 𝓑 x : ℤ) ≤ (q : ℤ) ^ 3 + q ^ 2 + q := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ (q : ℤ) ^ 3 + q ^ 2 + q - 1 by nlinarith)
  nlinarith

lemma sum_deg (h : Cfg q 𝓑) : ∑ x, (cnt 𝓑 x : ℤ) = #𝓑 * ((q : ℤ) ^ 3 + q ^ 2 + q) := by
  rw [← Nat.cast_sum, sum_cnt, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun B hB => ?_
  rw [univ_inter, h.sizez hB]

/-- Every point lies in exactly `r = k + 1` blocks. -/
lemma deg_eq (h : Cfg q 𝓑) (x : X) : (cnt 𝓑 x : ℤ) = (q : ℤ) ^ 3 + q ^ 2 + q + 1 := by
  have h1 : ∑ x : X, ((q : ℤ) ^ 3 + q ^ 2 + q + 1) = ∑ x, (cnt 𝓑 x : ℤ) := by
    refine le_antisymm (sum_le_sum fun x _ => h.deg_ge x) ?_
    rw [h.sum_deg, sum_const, nsmul_eq_mul, card_univ, h.cardX]
    have h2 : (#𝓑 : ℤ) ≤ (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q := by exact_mod_cast h.few
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ (q : ℤ) ^ 3 + q ^ 2 + q by positivity)
    linarith
  exact ((sum_eq_sum_iff_of_le fun x _ => h.deg_ge x).1 h1 x (mem_univ x)).symm

/-- There are exactly `b = q ^ 4 + q ^ 3 + q ^ 2 + q` blocks. -/
lemma card_eq (h : Cfg q 𝓑) : (#𝓑 : ℤ) = (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q := by
  have h1 := h.sum_deg
  simp_rw [h.deg_eq] at h1
  rw [sum_const, nsmul_eq_mul, card_univ, h.cardX] at h1
  have hq := h.hqz
  have h2 : (0 : ℤ) < (q : ℤ) ^ 3 + q ^ 2 + q := by positivity
  refine mul_right_cancel₀ h2.ne' ?_
  linarith

lemma f_nonneg (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) : 0 ≤ f q 𝓑 x y := by
  have := h.pair_ge (card_pair hxy)
  rw [← Q_eq_through] at this
  unfold f; linarith

/-- Every point lies on at least `q + 1` blocks of `I_{xy}`. -/
lemma g_nonneg (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (z : X) : 0 ≤ g q 𝓑 x y z := by
  have hf := h.f_nonneg hxy
  by_cases hzx : z = x
  · rw [hzx, g_left]; positivity
  by_cases hzy : z = y
  · rw [hzy, g_right]; positivity
  have := h.triple_ge (S := {z, x, y}) (card_eq_three.2 ⟨z, x, y, hzx, hzy, hxy, rfl⟩)
  rw [← cnt_through, ← Q_eq_through] at this
  unfold g; linarith

/-- First sum of excesses: `∑_{y ≠ x} f_{xy} = n - 1`. -/
lemma sum_f (h : Cfg q 𝓑) (x : X) : ∑ y ∈ univ.erase x, f q 𝓑 x y = (q : ℤ) ^ 2 + q := by
  have h1 : ∑ y ∈ univ.erase x, (#(Q 𝓑 x y) : ℤ)
      = cnt 𝓑 x * ((q : ℤ) ^ 3 + q ^ 2 + q - 1) := by
    simp_rw [← cnt_eq_card_Q]
    rw [← Nat.cast_sum, sum_cnt, Nat.cast_sum, cnt, ← nsmul_eq_mul]
    refine sum_eq_card_nsmul fun B hB => ?_
    obtain ⟨hB, hx⟩ := mem_filter.1 hB
    have e : univ.erase x ∩ B = B.erase x := by
      ext z; simp only [mem_inter, mem_erase, mem_univ]; tauto
    have h2 := card_erase_add_one hx
    have h3 := h.sizez hB
    rw [e, ← h3, ← h2]; push_cast; ring
  have h4 := card_erase_add_one (mem_univ x)
  rw [card_univ] at h4
  have h5 := h.cardX
  have h6 : (#((univ : Finset X).erase x) : ℤ) = (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 - 1 := by
    rw [← h5, ← h4]; push_cast; ring
  unfold f
  rw [sum_sub_distrib, h1, h.deg_eq, sum_const, nsmul_eq_mul, h6]
  ring

lemma sum_cnt_Q (h : Cfg q 𝓑) {𝓠 : Finset (Finset X)} (h𝓠 : 𝓠 ⊆ 𝓑) :
    ∑ z, (cnt 𝓠 z : ℤ) = #𝓠 * ((q : ℤ) ^ 3 + q ^ 2 + q) := by
  rw [← Nat.cast_sum, sum_cnt, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun B hB => ?_
  rw [univ_inter, h.sizez (h𝓠 hB)]

/-- Second sum of excesses: `∑_z g_z = k (1 + f_p)`, over all points. -/
lemma sum_g (h : Cfg q 𝓑) (x y : X) :
    ∑ z, g q 𝓑 x y z = ((q : ℤ) ^ 3 + q ^ 2 + q) * (1 + f q 𝓑 x y) := by
  unfold g f
  rw [sum_sub_distrib, h.sum_cnt_Q (Q_sub 𝓑 x y), sum_const, nsmul_eq_mul, card_univ, h.cardX]
  ring

end Cfg

end LineDeletion
