/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Cores (Section 6 of PROOF.md) and the number of cores that contain a positive pair (Section 7).
A core is represented by its common set `S`; its blocks are the blocks that contain `S`.
-/
import LineDeletion.Overlap
import Mathlib.Algebra.Order.Chebyshev

set_option linter.unusedSectionVars false

namespace LineDeletion

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The points common to all blocks through `x` and `y`. -/
def common (𝓑 : Finset (Finset X)) (x y : X) : Finset X := {z | ∀ B ∈ Q 𝓑 x y, z ∈ B}

/-- `S` is the common set of a core: `S` is the common set of a tight pair and has `q + 1`
points. -/
def IsCore (q : ℕ) (𝓑 : Finset (Finset X)) (S : Finset X) : Prop :=
  ∃ x y, x ≠ y ∧ f q 𝓑 x y = 0 ∧ S = common 𝓑 x y ∧ #S = q + 1

open Classical in
/-- All cores. -/
noncomputable def cores (q : ℕ) (𝓑 : Finset (Finset X)) : Finset (Finset X) :=
  {S | IsCore q 𝓑 S}

lemma mem_cores {q : ℕ} {𝓑 : Finset (Finset X)} {S : Finset X} :
    S ∈ cores q 𝓑 ↔ IsCore q 𝓑 S := by simp [cores]

/-- The cores that contain both `a` and `b`. -/
noncomputable def coresAt (q : ℕ) (𝓑 : Finset (Finset X)) (a b : X) : Finset (Finset X) :=
  {S ∈ cores q 𝓑 | a ∈ S ∧ b ∈ S}

lemma mem_coresAt {q : ℕ} {𝓑 : Finset (Finset X)} {S : Finset X} {a b : X} :
    S ∈ coresAt q 𝓑 a b ↔ IsCore q 𝓑 S ∧ a ∈ S ∧ b ∈ S := by
  rw [coresAt, mem_filter, mem_cores]

lemma mem_common {𝓑 : Finset (Finset X)} {x y z : X} :
    z ∈ common 𝓑 x y ↔ ∀ B ∈ Q 𝓑 x y, z ∈ B := by simp [common]

lemma left_mem_common (𝓑 : Finset (Finset X)) (x y : X) : x ∈ common 𝓑 x y :=
  mem_common.2 fun _ hB => (mem_Q.1 hB).2.1

lemma right_mem_common (𝓑 : Finset (Finset X)) (x y : X) : y ∈ common 𝓑 x y :=
  mem_common.2 fun _ hB => (mem_Q.1 hB).2.2

/-- For a tight pair: `z` is a common point if and only if its omission is zero. -/
lemma mem_common_iff {q : ℕ} {𝓑 : Finset (Finset X)} {x y z : X} (ht : f q 𝓑 x y = 0) :
    z ∈ common 𝓑 x y ↔ om q 𝓑 x y z = 0 := by
  have h1 : z ∈ common 𝓑 x y ↔ cnt (Q 𝓑 x y) z = #(Q 𝓑 x y) := by
    rw [mem_common, cnt, card_filter_eq_iff]
  have h2 := Cfg.cnt_om q 𝓑 x y z
  rw [h1]
  unfold f at ht
  constructor
  · intro h3; rw [h3] at h2; linarith
  · intro h3; rw [h3] at h2
    have : (cnt (Q 𝓑 x y) z : ℤ) = #(Q 𝓑 x y) := by linarith
    exact_mod_cast this

lemma Q_eq_through_common (𝓑 : Finset (Finset X)) (x y : X) :
    Q 𝓑 x y = through 𝓑 (common 𝓑 x y) := by
  ext B
  rw [mem_through]
  refine ⟨fun hB => ⟨(mem_Q.1 hB).1, fun z hz => mem_common.1 hz B hB⟩, fun hB => mem_Q.2
    ⟨hB.1, hB.2 (left_mem_common 𝓑 x y), hB.2 (right_mem_common 𝓑 x y)⟩⟩

lemma through_subset_Q {𝓑 : Finset (Finset X)} {S : Finset X} {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : through 𝓑 S ⊆ Q 𝓑 x y := fun _ hB =>
  mem_Q.2 ⟨(mem_through.1 hB).1, (mem_through.1 hB).2 hx, (mem_through.1 hB).2 hy⟩

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)} {S : Finset X}

lemma core_card (hS : IsCore q 𝓑 S) : #S = q + 1 := by obtain ⟨_, _, _, _, _, hc⟩ := hS; exact hc

/-- A core comes from a selected set without omissions. -/
lemma core_sel (hS : IsCore q 𝓑 S) :
    ∃ x y, Sel q 𝓑 x y S ∧ XX q 𝓑 x y S = 0 ∧ Q 𝓑 x y = through 𝓑 S := by
  obtain ⟨x, y, hxy, ht, hSc, hc⟩ := hS
  have h0 : ∀ z ∈ S, om q 𝓑 x y z = 0 := fun z hz => (mem_common_iff ht).1 (hSc ▸ hz)
  refine ⟨x, y, ⟨hxy, ht, hSc ▸ left_mem_common 𝓑 x y, hSc ▸ right_mem_common 𝓑 x y, hc,
    fun z hz u _ => ?_⟩, sum_eq_zero h0, hSc ▸ Q_eq_through_common 𝓑 x y⟩
  have h1 := h0 z hz
  have h2 := om_nonneg ht u
  unfold om at h1 h2; linarith

lemma core_card_through (hS : IsCore q 𝓑 S) : (#(through 𝓑 S) : ℤ) = q ^ 2 + q + 1 := by
  obtain ⟨x, y, h1, -, h2⟩ := core_sel hS
  have := h1.tight
  rw [← h2]; unfold f at this; linarith

lemma core_out_ge (h : Cfg q 𝓑) (hS : IsCore q 𝓑 S) (z : X) :
    (q : ℤ) + 1 ≤ cnt (through 𝓑 S) z := by
  obtain ⟨x, y, h1, -, h2⟩ := core_sel hS
  have := h.g_nonneg h1.ne z
  rw [← h2]; unfold g at this; linarith

/-- The excess outside the common set of a core sums to at most `q`. -/
lemma core_tail (h : Cfg q 𝓑) (hS : IsCore q 𝓑 S) {P : Finset X} (hP : Disjoint P S) :
    ∑ z ∈ P, ((cnt (through 𝓑 S) z : ℤ) - (q + 1)) ≤ q := by
  obtain ⟨x, y, h1, h0, h2⟩ := core_sel hS
  have h3 := h.sum_tail h1
  rw [h0, add_zero] at h3
  rw [← h2]
  refine le_trans ?_ h3.le
  exact sum_le_sum_of_subset_of_nonneg
    (fun z hz => mem_compl.2 (disjoint_left.1 hP hz)) fun z _ _ => h.g_nonneg h1.ne z

/-- A point outside the common set is on at most `2 q + 1` blocks of the core. -/
lemma core_out_le (h : Cfg q 𝓑) (hS : IsCore q 𝓑 S) {z : X} (hz : z ∉ S) :
    (cnt (through 𝓑 S) z : ℤ) ≤ 2 * q + 1 := by
  have := h.core_tail hS (P := {z}) (disjoint_singleton_left.2 hz)
  rw [sum_singleton] at this
  linarith

/-- `d_p ≤ A` for the blocks of a core. -/
lemma core_DD (h : Cfg q 𝓑) (hS : IsCore q 𝓑 S) :
    DD q (through 𝓑 S) ≤ (q : ℤ) ^ 2 - q ^ 3 := by
  obtain ⟨x, y, h1, h0, h2⟩ := core_sel hS
  have h3 := h.loss_ge h1
  rw [h0] at h3
  rw [← h2]
  change dd q 𝓑 x y ≤ _
  linarith

/-- A tight pair inside a core has the same blocks. -/
lemma core_Q_eq (hS : IsCore q 𝓑 S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (ht : f q 𝓑 x y = 0) : Q 𝓑 x y = through 𝓑 S := by
  refine (eq_of_subset_of_card_le (through_subset_Q hx hy) ?_).symm
  have h1 := core_card_through hS
  unfold f at ht
  have : (#(Q 𝓑 x y) : ℤ) ≤ #(through 𝓑 S) := by linarith
  exact_mod_cast this

/-- A tight pair lies in at most one core, its own. -/
lemma core_eq_common (hS : IsCore q 𝓑 S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (ht : f q 𝓑 x y = 0) : S = common 𝓑 x y := by
  have h1 := core_Q_eq hS hx hy ht
  obtain ⟨a, b, -, -, rfl, -⟩ := hS
  ext z
  rw [mem_common, mem_common, h1, ← Q_eq_through_common]

/-- A core contains a positive pair. -/
lemma core_pos (h : Cfg q 𝓑) (hS : IsCore q 𝓑 S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ 0 < f q 𝓑 a b := by
  by_contra! hcon
  have hcS := core_card hS
  have hT := core_card_through hS
  have h1 : ∀ B ∈ 𝓑 \ through 𝓑 S, #(S ∩ B) ≤ 1 := by
    intro B hB
    rw [mem_sdiff] at hB
    rw [card_le_one]
    intro a ha b hb
    rw [mem_inter] at ha hb
    by_contra hab
    have ht := le_antisymm (hcon a ha.1 b hb.1 hab) (h.f_nonneg hab)
    exact hB.2 (core_Q_eq hS ha.1 hb.1 ht ▸ mem_Q.2 ⟨hB.1, ha.2, hb.2⟩)
  have h2 : ∀ B ∈ through 𝓑 S, #(S ∩ B) = q + 1 := fun B hB => by
    rw [inter_eq_left.2 (mem_through.1 hB).2, hcS]
  have h3 := sum_cnt 𝓑 S
  have hsub := through_sub 𝓑 S
  rw [← sum_sdiff hsub, sum_congr rfl h2, sum_const, smul_eq_mul] at h3
  have h4 : ∑ B ∈ 𝓑 \ through 𝓑 S, #(S ∩ B) ≤ #(𝓑 \ through 𝓑 S) := by
    simpa using sum_le_card_nsmul _ _ 1 h1
  have h5 := card_sdiff_add_card_eq_card hsub
  have h6 : (∑ z ∈ S, (cnt 𝓑 z : ℤ)) = (q + 1) * ((q : ℤ) ^ 3 + q ^ 2 + q + 1) := by
    simp_rw [h.deg_eq]; rw [sum_const, hcS, nsmul_eq_mul]; push_cast; ring
  have h7 := h.card_eq
  have h8 : (∑ z ∈ S, (cnt 𝓑 z : ℤ))
      ≤ (#(𝓑 \ through 𝓑 S) : ℤ) + #(through 𝓑 S) * (q + 1) := by
    rw [← Nat.cast_sum, h3]; push_cast; exact_mod_cast Nat.add_le_add_right h4 _
  have h9 : (#(𝓑 \ through 𝓑 S) : ℤ) + #(through 𝓑 S) = #𝓑 := by exact_mod_cast h5
  rw [hT] at h8 h9
  linarith

/-- Two different cores share at most `2 q + 1` blocks. -/
lemma core_inter (h : Cfg q 𝓑) {S' : Finset X} (hS : IsCore q 𝓑 S) (hS' : IsCore q 𝓑 S')
    (hne : S ≠ S') : (#(through 𝓑 S ∩ through 𝓑 S') : ℤ) ≤ 2 * q + 1 := by
  obtain ⟨z, hz', hz⟩ : ∃ z ∈ S', z ∉ S := by
    by_contra! hcon
    exact hne (eq_of_subset_of_card_le hcon (by rw [core_card hS, core_card hS'])).symm
  refine le_trans ?_ (h.core_out_le hS hz)
  exact_mod_cast card_le_card fun B hB => by
    rw [mem_inter] at hB
    exact mem_filter.2 ⟨hB.1, (mem_through.1 hB.2).2 hz'⟩

/-- A pair in two different cores has at least `2 n - (2 q + 1)` blocks. -/
lemma two_cores (h : Cfg q 𝓑) {S' : Finset X} (hS : IsCore q 𝓑 S) (hS' : IsCore q 𝓑 S')
    (hne : S ≠ S') {a b : X} (ha : a ∈ S) (hb : b ∈ S) (ha' : a ∈ S') (hb' : b ∈ S') :
    (q : ℤ) ^ 2 - q ≤ f q 𝓑 a b := by
  have h1 := h.core_inter hS hS' hne
  have h2 := card_union_add_card_inter (through 𝓑 S) (through 𝓑 S')
  have h3 := card_le_card (union_subset (through_subset_Q (𝓑 := 𝓑) ha hb)
    (through_subset_Q (𝓑 := 𝓑) ha' hb'))
  have h4 := core_card_through hS
  have h5 := core_card_through hS'
  have h2' : (#(through 𝓑 S ∪ through 𝓑 S') : ℤ) + #(through 𝓑 S ∩ through 𝓑 S')
      = #(through 𝓑 S) + #(through 𝓑 S') := by exact_mod_cast h2
  have h3' : (#(through 𝓑 S ∪ through 𝓑 S') : ℤ) ≤ #(Q 𝓑 a b) := by exact_mod_cast h3
  unfold f
  linarith

/-- `f_{ab} ≤ n - 1`. -/
lemma f_le (h : Cfg q 𝓑) {a b : X} (hab : a ≠ b) : f q 𝓑 a b ≤ (q : ℤ) ^ 2 + q := by
  rw [← h.sum_f a]
  exact single_le_sum (f := fun y => f q 𝓑 a y)
    (fun y hy => h.f_nonneg (ne_of_mem_erase hy).symm) (mem_erase.2 ⟨hab.symm, mem_univ b⟩)

/-- Two or more cores at a pair need `f ≥ q ^ 2 - q`. -/
lemma f_ge_of_two (h : Cfg q 𝓑) {a b : X} (hm : 2 ≤ #(coresAt q 𝓑 a b)) :
    (q : ℤ) ^ 2 - q ≤ f q 𝓑 a b := by
  obtain ⟨S, hS, S', hS', hne⟩ := one_lt_card.1 hm
  obtain ⟨c, ha, hb⟩ := mem_coresAt.1 hS
  obtain ⟨c', ha', hb'⟩ := mem_coresAt.1 hS'
  exact h.two_cores c c' hne ha hb ha' hb'

/-- Every core at `ab` has a point that lies in no other core at `ab`. -/
lemma private_point (h : Cfg q 𝓑) {a b : X} (hS : S ∈ coresAt q 𝓑 a b) :
    ∃ z ∈ S, ∀ S' ∈ coresAt q 𝓑 a b, S' ≠ S → z ∉ S' := by
  by_contra! hcon
  obtain ⟨c, ha, hb⟩ := mem_coresAt.1 hS
  have hq := h.hqz
  -- a point different from `a` that lies in a second core has a large excess with `a`
  have h1 : ∀ z ∈ S, z ≠ a → (q : ℤ) ^ 2 - q ≤ f q 𝓑 a z := by
    intro z hz _
    obtain ⟨S', hS', hne, hz'⟩ := hcon z hz
    obtain ⟨c', ha', -⟩ := mem_coresAt.1 hS'
    exact h.two_cores c c' hne.symm ha hz ha' hz'
  -- there are `q ≥ 3` such points
  have h2 : ((q : ℤ)) * (q ^ 2 - q) ≤ ∑ z ∈ S.erase a, f q 𝓑 a z := by
    have e := card_erase_of_mem ha
    rw [core_card c, Nat.add_sub_cancel] at e
    have := card_nsmul_le_sum (S.erase a) (fun z => f q 𝓑 a z) ((q : ℤ) ^ 2 - q)
      fun z hz => h1 z (mem_of_mem_erase hz) (ne_of_mem_erase hz)
    rwa [e, nsmul_eq_mul] at this
  have h3 : ∑ z ∈ S.erase a, f q 𝓑 a z ≤ ∑ z ∈ univ.erase a, f q 𝓑 a z :=
    sum_le_sum_of_subset_of_nonneg (erase_subset_erase a (subset_univ S))
      fun z hz _ => h.f_nonneg (ne_of_mem_erase hz).symm
  rw [h.sum_f a] at h3
  nlinarith

/-- The double count with the Cauchy–Schwarz inequality:
`m n ^ 2 ≤ (n + f) (n - 1 + m (q + 1))`. -/
lemma cores_cs (h : Cfg q 𝓑) {a b : X} (hm : 2 ≤ #(coresAt q 𝓑 a b)) :
    (#(coresAt q 𝓑 a b) : ℤ) * (q ^ 2 + q + 1) ^ 2
      ≤ (q ^ 2 + q + 1 + f q 𝓑 a b) * (q ^ 2 + q + #(coresAt q 𝓑 a b) * (q + 1)) := by
  set 𝒞 := coresAt q 𝓑 a b with h𝒞
  set m : ℤ := (#𝒞 : ℤ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast (by omega : 0 < #𝒞)
  have hcore : ∀ S ∈ 𝒞, IsCore q 𝓑 S := fun S hS => (mem_coresAt.1 hS).1
  have : Nonempty X := ⟨a⟩
  choose! p hp1 hp2 using fun S (hS : S ∈ 𝒞) => h.private_point hS
  -- the overlaps with one core
  have h1 : ∀ S ∈ 𝒞, ∑ S' ∈ 𝒞, (#(through 𝓑 S ∩ through 𝓑 S') : ℤ)
      ≤ q ^ 2 + q + m * (q + 1) := by
    intro S hS
    have hinj : Set.InjOn p (𝒞.erase S : Set (Finset X)) := by
      intro A hA B hB hAB
      by_contra hne
      have hA' := mem_of_mem_erase (mem_coe.1 hA)
      have hB' := mem_of_mem_erase (mem_coe.1 hB)
      exact hp2 A hA' B hB' (Ne.symm hne) (hAB ▸ hp1 B hB')
    have hdis : Disjoint ((𝒞.erase S).image p) S := by
      rw [disjoint_left]
      intro z hz hzS
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hz
      exact hp2 A (mem_of_mem_erase hA) S hS (ne_of_mem_erase hA).symm hzS
    have h2 := h.core_tail (hcore S hS) hdis
    rw [sum_image hinj] at h2
    have h3 : ∑ S' ∈ 𝒞.erase S, ((#(through 𝓑 S ∩ through 𝓑 S') : ℤ) - (q + 1))
        ≤ ∑ S' ∈ 𝒞.erase S, ((cnt (through 𝓑 S) (p S') : ℤ) - (q + 1)) := by
      refine sum_le_sum fun S' hS' => sub_le_sub_right ?_ _
      exact_mod_cast card_le_card fun B hB => by
        rw [mem_inter] at hB
        exact mem_filter.2 ⟨hB.1, (mem_through.1 hB.2).2 (hp1 S' (mem_of_mem_erase hS'))⟩
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h3
    have h4 := card_erase_add_one hS
    have h4' : (#(𝒞.erase S) : ℤ) = m - 1 := by rw [hmdef, ← h4]; push_cast; ring
    rw [h4'] at h3
    rw [← add_sum_erase _ _ hS, inter_self, core_card_through (hcore S hS)]
    linarith
  have h2 : ∑ S ∈ 𝒞, ∑ S' ∈ 𝒞, (#(through 𝓑 S ∩ through 𝓑 S') : ℤ)
      ≤ m * (q ^ 2 + q + m * (q + 1)) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ h1
  -- the multiplicities of the blocks through `ab`
  set μ : Finset X → ℤ := fun B => ∑ S ∈ 𝒞, if B ∈ through 𝓑 S then 1 else 0 with hμ
  have hsub : ∀ S ∈ 𝒞, through 𝓑 S ⊆ Q 𝓑 a b := fun S hS =>
    through_subset_Q (mem_coresAt.1 hS).2.1 (mem_coresAt.1 hS).2.2
  have h3 : ∑ B ∈ Q 𝓑 a b, μ B = m * (q ^ 2 + q + 1) := by
    rw [hμ, sum_comm, ← nsmul_eq_mul]
    refine sum_eq_card_nsmul fun S hS => ?_
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 (hsub S hS),
      core_card_through (hcore S hS)]
  have h4 : ∑ B ∈ Q 𝓑 a b, μ B ^ 2
      = ∑ S ∈ 𝒞, ∑ S' ∈ 𝒞, (#(through 𝓑 S ∩ through 𝓑 S') : ℤ) := by
    have e1 : ∀ B, μ B ^ 2 = ∑ S ∈ 𝒞, ∑ S' ∈ 𝒞,
        if B ∈ through 𝓑 S ∩ through 𝓑 S' then (1 : ℤ) else 0 := by
      intro B
      rw [sq, hμ, sum_mul_sum]
      refine sum_congr rfl fun S _ => sum_congr rfl fun S' _ => ?_
      by_cases c1 : B ∈ through 𝓑 S <;> by_cases c2 : B ∈ through 𝓑 S' <;> simp [c1, c2]
    simp_rw [e1]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S' _ => ?_
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 (inter_subset_left.trans (hsub S hS))]
  have h5 := sq_sum_le_card_mul_sum_sq (s := Q 𝓑 a b) (f := μ)
  have h6 : (#(Q 𝓑 a b) : ℤ) = q ^ 2 + q + 1 + f q 𝓑 a b := by unfold f; ring
  rw [h3, h4, h6] at h5
  have h7 : (0 : ℤ) ≤ q ^ 2 + q + 1 + f q 𝓑 a b := by rw [← h6]; positivity
  have h8 := h5.trans (mul_le_mul_of_nonneg_left h2 h7)
  refine le_of_mul_le_mul_left ?_ hm0
  linarith

/-- Section 7 of PROOF.md: at most `f / 2` cores contain a positive pair with `f ≥ 6`. -/
theorem cores_le (h : Cfg q 𝓑) {a b : X} (hab : a ≠ b) (hf : 6 ≤ f q 𝓑 a b) :
    2 * (#(coresAt q 𝓑 a b) : ℤ) ≤ f q 𝓑 a b := by
  by_cases hm : 2 ≤ #(coresAt q 𝓑 a b)
  swap
  · have : (#(coresAt q 𝓑 a b) : ℤ) ≤ 1 := by exact_mod_cast (by omega : #(coresAt q 𝓑 a b) ≤ 1)
    linarith
  have h1 := h.cores_cs hm
  have h2 := h.f_ge_of_two hm
  have h3 := h.f_le hab
  have hq := h.hqz
  set m : ℤ := (#(coresAt q 𝓑 a b) : ℤ) with hmdef
  have hm2 : 2 ≤ m := by rw [hmdef]; exact_mod_cast hm
  set F := f q 𝓑 a b with hF
  rcases hq.eq_or_lt with h4 | h4
  · -- `q = 3`
    rw [← h4] at h1 h3
    norm_num at h1 h3
    by_contra! hcon
    interval_cases F <;> omega
  · -- `q ≥ 4`
    have hq4 : (4 : ℤ) ≤ q := h4
    by_contra! hcon
    have hf12 : 12 ≤ F := by nlinarith
    have hm7 : 7 ≤ m := by omega
    set n : ℤ := (q : ℤ) ^ 2 + q + 1 with hn
    have hn0 : 0 < n := by positivity
    have e1 : (n + F) * ((q : ℤ) ^ 2 + q + m * (q + 1))
        ≤ (2 * n) * ((q : ℤ) ^ 2 + q + m * (q + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e2 : n * (m * n) ≤ n * (2 * ((q : ℤ) ^ 2 + q + m * (q + 1))) := by linarith
    have e3 := le_of_mul_le_mul_left e2 hn0
    have e4 : 0 ≤ (m - 7) * (n - 2 * (q + 1)) := mul_nonneg (by linarith) (by rw [hn]; nlinarith)
    have e5 : 7 * (n - 2 * (q + 1)) ≤ 2 * ((q : ℤ) ^ 2 + q) := by linarith
    rw [hn] at e5
    nlinarith

/-! ### The charge of a core -/

/-- The number of ordered tight pairs in `S`. -/
def tau (q : ℕ) (𝓑 : Finset (Finset X)) (S : Finset X) : ℕ :=
  #{p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 = 0}

/-- The number of ordered positive pairs in `S`. -/
def rho (q : ℕ) (𝓑 : Finset (Finset X)) (S : Finset X) : ℕ :=
  #{p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 ≠ 0}

lemma tau_add_rho (hS : IsCore q 𝓑 S) : (tau q 𝓑 S : ℤ) + rho q 𝓑 S = q * (q + 1) := by
  have hc := core_card hS
  have h1 : tau q 𝓑 S + rho q 𝓑 S = #S.offDiag := by
    have e : S.offDiag = {p ∈ pairs X | p.1 ∈ S ∧ p.2 ∈ S} := by
      ext p; rw [mem_offDiag, mem_filter, mem_pairs]; tauto
    have e2 := card_filter_add_card_filter_not (s := {p ∈ pairs X | p.1 ∈ S ∧ p.2 ∈ S})
      fun p => f q 𝓑 p.1 p.2 = 0
    rw [filter_filter, filter_filter] at e2
    rw [e]
    exact e2
  have h2 : (((q + 1) * (q + 1) - (q + 1) : ℕ) : ℤ) = q * (q + 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  rw [offDiag_card, hc] at h1
  rw [← h2, ← h1]; push_cast; ring

/-- If all pairs in `T ⊆ S` are positive, they count in `rho`. -/
lemma le_rho {T : Finset X} (hTS : T ⊆ S)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → f q 𝓑 a b ≠ 0) : (#T : ℤ) * (#T - 1) ≤ rho q 𝓑 S := by
  have hsub : T.offDiag ⊆ {p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 ≠ 0} := by
    intro p hp
    have h1 := mem_offDiag.1 hp
    exact mem_filter.2 ⟨mem_pairs.2 h1.2.2, ⟨hTS h1.1, hTS h1.2.1⟩, hT _ h1.1 _ h1.2.1 h1.2.2⟩
  have h1 := card_le_card hsub
  rw [offDiag_card] at h1
  have h2 : ((#T * #T - #T : ℕ) : ℤ) = #T * (#T - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  rw [← h2]
  exact_mod_cast h1

lemma two_le_rho (h : Cfg q 𝓑) (hS : IsCore q 𝓑 S) : (2 : ℤ) ≤ rho q 𝓑 S := by
  obtain ⟨a, ha, b, hb, hab, hf⟩ := h.core_pos hS
  have h1 := le_rho (T := {a, b}) (S := S) (q := q) (𝓑 := 𝓑)
    (by simp [insert_subset_iff, ha, hb]) (by
      intro c hc d hd hcd
      simp only [mem_insert, mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact absurd rfl hcd
      · exact hf.ne'
      · rw [f_comm]; exact hf.ne'
      · exact absurd rfl hcd)
  rw [card_pair hab] at h1
  push_cast at h1
  linarith

/-- What a core `S` sends to each ordered positive pair of `S`. -/
noncomputable def coreShare (q : ℕ) (𝓑 : Finset (Finset X)) (S : Finset X) : ℚ :=
  4 * q ^ 2 * (tau q 𝓑 S : ℚ) / rho q 𝓑 S

/-- One core sends a pair at most `J₀ = (c - 1) C = 2 q ^ 2 (q ^ 2 + q - 2)`. -/
lemma coreShare_le (h : Cfg q 𝓑) (hS : IsCore q 𝓑 S) :
    coreShare q 𝓑 S ≤ 2 * q ^ 2 * ((q : ℚ) ^ 2 + q - 2) := by
  have h1 : (2 : ℚ) ≤ rho q 𝓑 S := by exact_mod_cast h.two_le_rho hS
  have h2 : (tau q 𝓑 S : ℚ) + rho q 𝓑 S = q * (q + 1) := by exact_mod_cast tau_add_rho hS
  have h3 : (0 : ℚ) ≤ tau q 𝓑 S := by positivity
  rw [coreShare, div_le_iff₀ (by linarith)]
  have h4 : 2 * (tau q 𝓑 S : ℚ) ≤ ((q : ℚ) ^ 2 + q - 2) * rho q 𝓑 S := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℚ) ≤ 2 * q ^ 2 by positivity)
  linarith

end Cfg

end LineDeletion
