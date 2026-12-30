/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 9 of PROOF.md: the charges move everything above `B` to the positive pairs, inequality (8),
and the signed count gives the contradiction.
-/
import LineDeletion.Local

set_option linter.unusedSectionVars false

namespace LineDeletion

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

lemma mem_coresAt_pairs (S : Finset X) (p : X × X) :
    S ∈ coresAt q 𝓑 p.1 p.2 ↔ S ∈ cores q 𝓑 ∧ p.1 ∈ S ∧ p.2 ∈ S := by
  rw [mem_coresAt, mem_cores]

/-- The cores give out what they take in. -/
lemma sum_jc (h : Cfg q 𝓑) :
    ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0, jc q 𝓑 p.1 p.2
      = ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0, ∑ _S ∈ coresAt q 𝓑 p.1 p.2, 4 * (q : ℚ) ^ 2 := by
  have h1 : ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0, ∑ _S ∈ coresAt q 𝓑 p.1 p.2, 4 * (q : ℚ) ^ 2
      = ∑ S ∈ cores q 𝓑, 4 * (q : ℚ) ^ 2 * tau q 𝓑 S := by
    rw [sum_comm' (t' := cores q 𝓑)
      (s' := fun S => {p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 = 0})]
    · refine sum_congr rfl fun S _ => ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
    · intro p S; rw [mem_coresAt_pairs, mem_filter, mem_filter]; tauto
  have h2 : ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0, jc q 𝓑 p.1 p.2
      = ∑ S ∈ cores q 𝓑, 4 * (q : ℚ) ^ 2 * tau q 𝓑 S := by
    unfold jc
    rw [sum_comm' (t' := cores q 𝓑)
      (s' := fun S => {p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 ≠ 0})]
    · refine sum_congr rfl fun S hS => ?_
      have h3 : (2 : ℚ) ≤ rho q 𝓑 S := by exact_mod_cast h.two_le_rho (mem_cores.1 hS)
      rw [sum_const, nsmul_eq_mul]
      change (rho q 𝓑 S : ℚ) * _ = _
      unfold coreShare
      field_simp
    · intro p S; rw [mem_coresAt_pairs, mem_filter, mem_filter]; tauto
  rw [h1, h2]

open Classical in
/-- The other sources give out their surplus. -/
lemma sum_jn (h : Cfg q 𝓑) :
    ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0, jn q 𝓑 p.1 p.2
      = ∑ p : X × X, if IsSrc q 𝓑 p.1 p.2 then (surplus q 𝓑 p.1 p.2 : ℚ) else 0 := by
  -- pairs that receive nothing
  have h1 : ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0, jn q 𝓑 p.1 p.2
      = ∑ p : X × X, jn q 𝓑 p.1 p.2 := by
    refine sum_subset (subset_univ _) fun p _ hp => ?_
    refine sum_eq_zero fun y _ => ?_
    have h2 : y ∉ inc q 𝓑 p.1 p.2 := by
      intro hy
      refine hp (mem_filter.2 ⟨mem_pairs.2 ?_, (h.inc_spec hy).1⟩)
      rcases mem_inc.1 hy with hs | hs
      · obtain ⟨S, t⟩ := h.sends_trans hs
        exact t.ne_left
      · obtain ⟨S, t⟩ := h.sends_trans hs
        exact t.ne_left.symm
    rw [mem_inc, not_or] at h2
    rw [term, ite_eq_right h2.1, ite_eq_right h2.2, add_zero]
  -- each source has one third point
  have h3 : ∀ a y : X, ∑ b, (if Sends q 𝓑 a y b then (surplus q 𝓑 a y : ℚ) / 2 else 0)
      = if IsSrc q 𝓑 a y then (surplus q 𝓑 a y : ℚ) / 2 else 0 := by
    intro a y
    by_cases hs : IsSrc q 𝓑 a y
    · simp [Sends, hs]
    · simp [Sends, hs]
  have h4 : ∑ a, ∑ b, ∑ y, (if Sends q 𝓑 a y b then (surplus q 𝓑 a y : ℚ) / 2 else 0)
      = ∑ a, ∑ y, if IsSrc q 𝓑 a y then (surplus q 𝓑 a y : ℚ) / 2 else 0 := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => h3 a y
  rw [h1, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [jn, term, sum_add_distrib]
  rw [h4]
  rw [sum_comm (f := fun a b => ∑ y, if Sends q 𝓑 b y a then (surplus q 𝓑 b y : ℚ) / 2 else 0), h4,
    ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

open Classical in
/-- A tight pair stays at `B` after the charging. -/
lemma dd_le_tight (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    (dd q 𝓑 x y : ℚ) ≤ allow q 0 + ∑ _S ∈ coresAt q 𝓑 x y, 4 * (q : ℚ) ^ 2
      + if IsSrc q 𝓑 x y then (surplus q 𝓑 x y : ℚ) else 0 := by
  have h0 : ((allow q 0 : ℤ) : ℚ) = -(q : ℚ) ^ 3 - 3 * q ^ 2 := by unfold allow; push_cast; ring
  have h1 : (0 : ℚ) ≤ ∑ _S ∈ coresAt q 𝓑 x y, 4 * (q : ℚ) ^ 2 := sum_nonneg fun _ _ => by positivity
  rw [h0]
  by_cases hc : #(common 𝓑 x y) = q + 1
  · have hS : IsCore q 𝓑 (common 𝓑 x y) := ⟨x, y, hxy, ht, rfl, hc⟩
    have h2 : common 𝓑 x y ∈ coresAt q 𝓑 x y :=
      mem_coresAt.2 ⟨hS, left_mem_common _ _ _, right_mem_common _ _ _⟩
    have h3 : 4 * (q : ℚ) ^ 2 ≤ ∑ _S ∈ coresAt q 𝓑 x y, 4 * (q : ℚ) ^ 2 :=
      single_le_sum (f := fun _ => 4 * (q : ℚ) ^ 2) (fun _ _ => by positivity) h2
    have h4 : (dd q 𝓑 x y : ℚ) ≤ q ^ 2 - q ^ 3 := by
      have := h.core_DD hS
      rw [← Q_eq_through_common] at this
      exact_mod_cast this
    rw [ite_eq_right fun hs : IsSrc q 𝓑 x y => hs.2.2.1 hc]
    linarith
  · by_cases hd : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y
    · rw [ite_eq_left (show IsSrc q 𝓑 x y from ⟨hxy, ht, hc, hd⟩)]
      unfold surplus; push_cast; linarith
    · rw [ite_eq_right fun hs : IsSrc q 𝓑 x y => hd hs.2.2.2]
      have : (dd q 𝓑 x y : ℚ) ≤ -(q : ℚ) ^ 3 - 3 * q ^ 2 := by exact_mod_cast not_lt.1 hd
      linarith

/-- A covering of the 4-subsets with at most `q ^ 4 + q ^ 3 + q ^ 2 + q` blocks does not exist. -/
theorem contradiction (h : Cfg q 𝓑) : False := by
  classical
  have hq := h.hqz
  have h1 : ((∑ p ∈ pairs X, allow q (f q 𝓑 p.1 p.2) : ℤ) : ℚ)
      ≤ ((∑ p ∈ pairs X, dd q 𝓑 p.1 p.2 : ℤ) : ℚ) := by exact_mod_cast h.signed_count
  push_cast at h1
  rw [← sum_filter_add_sum_filter_not (pairs X) fun p => f q 𝓑 p.1 p.2 = 0,
    ← sum_filter_add_sum_filter_not (pairs X) (fun p => f q 𝓑 p.1 p.2 = 0)
      (fun p => (dd q 𝓑 p.1 p.2 : ℚ))] at h1
  -- the tight pairs
  have h2 : ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0, (dd q 𝓑 p.1 p.2 : ℚ)
      ≤ ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0, (allow q (f q 𝓑 p.1 p.2) : ℚ)
        + ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0, ∑ _S ∈ coresAt q 𝓑 p.1 p.2, 4 * (q : ℚ) ^ 2
        + ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0,
          if IsSrc q 𝓑 p.1 p.2 then (surplus q 𝓑 p.1 p.2 : ℚ) else 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp, ht⟩ := mem_filter.1 hp
    have := h.dd_le_tight (mem_pairs.1 hp) ht
    rw [ht]; exact this
  have h3 : ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0,
      (if IsSrc q 𝓑 p.1 p.2 then (surplus q 𝓑 p.1 p.2 : ℚ) else 0)
      = ∑ p : X × X, if IsSrc q 𝓑 p.1 p.2 then (surplus q 𝓑 p.1 p.2 : ℚ) else 0 := by
    refine sum_subset (subset_univ _) fun p _ hp => ite_eq_right fun hs => hp ?_
    exact mem_filter.2 ⟨mem_pairs.2 hs.1, hs.2.1⟩
  -- a positive pair exists
  have hne : ({p ∈ pairs X | ¬ f q 𝓑 p.1 p.2 = 0} : Finset (X × X)).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hcon
    have h4 := h.sum_f_pairs
    rw [sum_eq_zero fun p hp => not_not.1 (hcon hp)] at h4
    have : (0 : ℤ) < ((q : ℤ) ^ 4 + q ^ 3 + q ^ 2) * (q ^ 2 + q) := by positivity
    linarith
  -- the positive pairs
  have h5 : ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0,
      ((dd q 𝓑 p.1 p.2 : ℚ) + (jc q 𝓑 p.1 p.2 + jn q 𝓑 p.1 p.2))
      < ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0, (allow q (f q 𝓑 p.1 p.2) : ℚ) :=
    sum_lt_sum_of_nonempty hne fun p hp =>
      h.local_bound (mem_pairs.1 (mem_filter.1 hp).1) (mem_filter.1 hp).2
  rw [sum_add_distrib, sum_add_distrib, h.sum_jc, h.sum_jn, ← h3] at h5
  linarith

end Cfg

end LineDeletion
