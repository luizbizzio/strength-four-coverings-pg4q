/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Sources that are not cores (Section 6 of PROOF.md) and the transfers that reach a positive pair
(Section 7).

Change with respect to PROOF.md: the source pairs are ordered, `(x, y)` and `(y, x)` may use
different selected points, and each sends half of its surplus to `(x, w)` and half to `(w, x)`. So
no choice has to be symmetric. The total over ordered pairs is the same.
-/
import LineDeletion.Cores

set_option linter.unusedSectionVars false

namespace LineDeletion

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- `xy` is a source with selected set `S`, and `w ∈ S` has the least positive omission. -/
structure Trans (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) (S : Finset X) (w : X) : Prop where
  sel : Sel q 𝓑 x y S
  big : -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y
  mem : w ∈ S
  pos : 0 < om q 𝓑 x y w
  min : ∀ z ∈ S, om q 𝓑 x y z = 0 ∨ om q 𝓑 x y w ≤ om q 𝓑 x y z

/-- A source that is not a core. -/
def IsSrc (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : Prop :=
  x ≠ y ∧ f q 𝓑 x y = 0 ∧ #(common 𝓑 x y) ≠ q + 1 ∧ -(q : ℤ) ^ 3 - 3 * q ^ 2 < dd q 𝓑 x y

/-- The surplus `d_p - B`. -/
def surplus (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℤ := dd q 𝓑 x y + q ^ 3 + 3 * q ^ 2

open Classical in
/-- The third point `w` used by the source `(x, y)`. -/
noncomputable def wit (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : X :=
  if h : ∃ w S, Trans q 𝓑 x y S w then h.choose else x

/-- The source `(a, y)` sends to `ab`. -/
def Sends (q : ℕ) (𝓑 : Finset (Finset X)) (a y b : X) : Prop := IsSrc q 𝓑 a y ∧ wit q 𝓑 a y = b

open Classical in
/-- What `ab` receives from the third point `y`, from `(a, y)` or from `(b, y)`. -/
noncomputable def term (q : ℕ) (𝓑 : Finset (Finset X)) (a b y : X) : ℚ :=
  (if Sends q 𝓑 a y b then (surplus q 𝓑 a y : ℚ) / 2 else 0)
    + if Sends q 𝓑 b y a then (surplus q 𝓑 b y : ℚ) / 2 else 0

open Classical in
/-- The third points of the transfers that reach `ab`. -/
noncomputable def inc (q : ℕ) (𝓑 : Finset (Finset X)) (a b : X) : Finset X :=
  {y | Sends q 𝓑 a y b ∨ Sends q 𝓑 b y a}

/-- What `ab` receives from the sources that are not cores: `j_*` of PROOF.md. -/
noncomputable def jn (q : ℕ) (𝓑 : Finset (Finset X)) (a b : X) : ℚ := ∑ y, term q 𝓑 a b y

/-- The number of blocks through `ab` or, for a tight pair, the omission: `h = n - |I_{aby}|`. -/
def hh (q : ℕ) (𝓑 : Finset (Finset X)) (a b y : X) : ℤ := q ^ 2 + q + 1 - cnt (Q 𝓑 a b) y

namespace Trans

variable {q : ℕ} {𝓑 : Finset (Finset X)} {x y w : X} {S : Finset X}

lemma ne_left (t : Trans q 𝓑 x y S w) : x ≠ w := by
  rintro rfl
  have := t.pos
  rw [Cfg.om_left t.sel.tight] at this
  exact lt_irrefl _ this

lemma ne_right (t : Trans q 𝓑 x y S w) : y ≠ w := by
  rintro rfl
  have := t.pos
  rw [Cfg.om_right t.sel.tight] at this
  exact lt_irrefl _ this

lemma positive (t : Trans q 𝓑 x y S w) (h : Cfg q 𝓑) : f q 𝓑 x w ≠ 0 ∧ f q 𝓑 y w ≠ 0 :=
  h.overlap t.sel t.big t.mem t.pos t.min

lemma hh_eq (_t : Trans q 𝓑 x y S w) : hh q 𝓑 x w y = om q 𝓑 x y w := by
  have := Cfg.cnt_om q 𝓑 x y w
  unfold hh; rw [cnt_Q_swap 𝓑 x w y]; linarith

/-- The omission is at most 3. -/
lemma om_le (t : Trans q 𝓑 x y S w) (h : Cfg q 𝓑) : om q 𝓑 x y w ≤ 3 := by
  rcases h.hq.eq_or_lt with h3 | h4
  · have hq : (q : ℤ) = 3 := by exact_mod_cast h3.symm
    have hd := t.big
    obtain ⟨-, -, -, h1⟩ := h.src_three t.sel h3.symm (by rw [hq] at hd; linarith) t.mem t.pos t.min
    omega
  · exact (Cfg.om_le_XX t.sel t.mem).trans (h.XX_le_big t.sel h4 t.big)

/-- Half of the surplus is at most `n`. -/
lemma surplus_le (t : Trans q 𝓑 x y S w) (h : Cfg q 𝓑) :
    surplus q 𝓑 x y ≤ 2 * (q ^ 2 + q + 1) := by
  unfold surplus
  rcases h.hq.eq_or_lt with h3 | h4
  · have hq : (q : ℤ) = 3 := by exact_mod_cast h3.symm
    have hd := t.big
    obtain ⟨-, -, -, h1⟩ := h.src_three t.sel h3.symm (by rw [hq] at hd; linarith) t.mem t.pos t.min
    rw [hq]; omega
  · have hq : (4 : ℤ) ≤ q := by exact_mod_cast h4
    have h1 := h.XX_le_big t.sel h4 t.big
    have h2 := (show (1 : ℤ) ≤ _ from t.pos).trans (Cfg.om_le_XX t.sel t.mem)
    have h3 := h.loss_ge t.sel
    set N := XX q 𝓑 x y S
    have h4 : 0 ≤ (N - 1) * ((q : ℤ) ^ 2 - q - 1 - N) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith

/-- The caps for `q = 3`. -/
lemma surplus_three (t : Trans q 𝓑 x y S w) (h : Cfg q 𝓑) (hq3 : q = 3) :
    (om q 𝓑 x y w = 1 ∧ surplus q 𝓑 x y ≤ 26 ∧ XX q 𝓑 x y S ≤ 4) ∨
    (om q 𝓑 x y w = 2 ∧ surplus q 𝓑 x y ≤ 20 ∧ XX q 𝓑 x y S ≤ 4) ∨
    (om q 𝓑 x y w = 3 ∧ surplus q 𝓑 x y ≤ 18 ∧ XX q 𝓑 x y S ≤ 3) := by
  have hq : (q : ℤ) = 3 := by exact_mod_cast hq3
  have hd := t.big
  obtain ⟨h0, -, -, h1⟩ := h.src_three t.sel hq3 (by rw [hq] at hd; linarith) t.mem t.pos t.min
  unfold surplus
  rw [hq]; omega

end Trans

lemma term_comm (q : ℕ) (𝓑 : Finset (Finset X)) (a b y : X) : term q 𝓑 a b y = term q 𝓑 b a y :=
  add_comm _ _

lemma jn_comm (q : ℕ) (𝓑 : Finset (Finset X)) (a b : X) : jn q 𝓑 a b = jn q 𝓑 b a :=
  sum_congr rfl fun y _ => term_comm q 𝓑 a b y

lemma mem_inc {q : ℕ} {𝓑 : Finset (Finset X)} {a b y : X} :
    y ∈ inc q 𝓑 a b ↔ Sends q 𝓑 a y b ∨ Sends q 𝓑 b y a := by simp [inc]

lemma inc_comm (q : ℕ) (𝓑 : Finset (Finset X)) (a b : X) : inc q 𝓑 a b = inc q 𝓑 b a := by
  ext y; rw [mem_inc, mem_inc, or_comm]

lemma hh_comm (q : ℕ) (𝓑 : Finset (Finset X)) (a b y : X) : hh q 𝓑 a b y = hh q 𝓑 b a y := by
  unfold hh; rw [Q_comm]

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- Every source that is not a core has a selected point with positive omission. -/
lemma exists_trans (h : Cfg q 𝓑) {x y : X} (hs : IsSrc q 𝓑 x y) :
    ∃ w S, Trans q 𝓑 x y S w := by
  obtain ⟨hxy, ht, hc, hd⟩ := hs
  obtain ⟨S, hS⟩ := h.exists_sel hxy ht
  have hne : ({z ∈ S | 0 < om q 𝓑 x y z} : Finset X).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hcon
    have h0 : ∀ z ∈ S, om q 𝓑 x y z = 0 := fun z hz =>
      le_antisymm (not_lt.1 (hcon hz)) (om_nonneg ht z)
    refine hc ?_
    have h1 : common 𝓑 x y = S := by
      refine Subset.antisymm (fun z hz => ?_) fun z hz => (mem_common_iff ht).2 (h0 z hz)
      by_contra hzS
      have h2 := single_le_sum (f := fun u => g q 𝓑 x y u) (h.tail_nonneg hS) (mem_compl.2 hzS)
      have h3 := h.sum_tail hS
      have h4 : XX q 𝓑 x y S = 0 := sum_eq_zero h0
      have h5 := (mem_common_iff ht).1 hz
      have hq := h.hqz
      rw [h3, h4] at h2
      unfold om at h5
      nlinarith
    rw [h1, hS.card]
  obtain ⟨w, hw, hmin⟩ := exists_min_image _ (fun z => om q 𝓑 x y z) hne
  obtain ⟨hwS, hw0⟩ := mem_filter.1 hw
  refine ⟨w, S, hS, hd, hwS, hw0, fun z hz => ?_⟩
  rcases (om_nonneg ht z).eq_or_lt with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr (hmin z (mem_filter.2 ⟨hz, h1⟩))

lemma sends_trans (h : Cfg q 𝓑) {a y b : X} (hs : Sends q 𝓑 a y b) :
    ∃ S, Trans q 𝓑 a y S b := by
  obtain ⟨hs, hw⟩ := hs
  have hex := h.exists_trans hs
  rw [wit, dite_eq_left hex] at hw
  rw [← hw]
  exact hex.choose_spec

/-- A third point does not send in both orientations. -/
lemma not_both (h : Cfg q 𝓑) {a y b : X} (h1 : Sends q 𝓑 a y b) (h2 : Sends q 𝓑 b y a) :
    False := by
  obtain ⟨S, t⟩ := h.sends_trans h1
  refine (t.positive h).2 ?_
  rw [f_comm]; exact h2.1.2.1

/-- What we need to know about one transfer to `ab`, in either orientation. -/
lemma inc_spec (h : Cfg q 𝓑) {a b y : X} (hy : y ∈ inc q 𝓑 a b) :
    f q 𝓑 a b ≠ 0 ∧ y ≠ a ∧ y ≠ b ∧ 1 ≤ hh q 𝓑 a b y ∧ hh q 𝓑 a b y ≤ 3 ∧
      term q 𝓑 a b y ≤ q ^ 2 + q + 1 ∧
      (∀ S, IsCore q 𝓑 S → a ∈ S → b ∈ S → y ∉ S) ∧
      (q = 3 → (hh q 𝓑 a b y = 1 ∧ term q 𝓑 a b y ≤ 13) ∨
        (hh q 𝓑 a b y = 2 ∧ term q 𝓑 a b y ≤ 10) ∨
        (hh q 𝓑 a b y = 3 ∧ term q 𝓑 a b y ≤ 9)) := by
  have key : ∀ a b : X, Sends q 𝓑 a y b → f q 𝓑 a b ≠ 0 ∧ y ≠ a ∧ y ≠ b ∧ 1 ≤ hh q 𝓑 a b y ∧
      hh q 𝓑 a b y ≤ 3 ∧ term q 𝓑 a b y ≤ q ^ 2 + q + 1 ∧
      (∀ S, IsCore q 𝓑 S → a ∈ S → b ∈ S → y ∉ S) ∧
      (q = 3 → (hh q 𝓑 a b y = 1 ∧ term q 𝓑 a b y ≤ 13) ∨
        (hh q 𝓑 a b y = 2 ∧ term q 𝓑 a b y ≤ 10) ∨
        (hh q 𝓑 a b y = 3 ∧ term q 𝓑 a b y ≤ 9)) := by
    intro a b hs
    obtain ⟨S, t⟩ := h.sends_trans hs
    have hte : term q 𝓑 a b y = (surplus q 𝓑 a y : ℚ) / 2 := by
      rw [term, ite_eq_left hs, ite_eq_right fun h2 => h.not_both hs h2, add_zero]
    refine ⟨(t.positive h).1, t.sel.ne.symm, t.ne_right, ?_, ?_, ?_, ?_, fun hq3 => ?_⟩
    · rw [t.hh_eq]; exact t.pos
    · rw [t.hh_eq]; exact t.om_le h
    · have h1 : (surplus q 𝓑 a y : ℚ) ≤ 2 * (q ^ 2 + q + 1) := by exact_mod_cast t.surplus_le h
      rw [hte]; linarith
    · intro S' hS' ha _ hy
      exact hs.1.2.2.1 (core_eq_common hS' ha hy t.sel.tight ▸ core_card hS')
    · rw [t.hh_eq, hte]
      rcases t.surplus_three h hq3 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · have h3 : (surplus q 𝓑 a y : ℚ) ≤ 26 := by exact_mod_cast h2
        exact Or.inl ⟨h1, by linarith⟩
      · have h3 : (surplus q 𝓑 a y : ℚ) ≤ 20 := by exact_mod_cast h2
        exact Or.inr (Or.inl ⟨h1, by linarith⟩)
      · have h3 : (surplus q 𝓑 a y : ℚ) ≤ 18 := by exact_mod_cast h2
        exact Or.inr (Or.inr ⟨h1, by linarith⟩)
  rcases mem_inc.1 hy with hs | hs
  · exact key a b hs
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := key b a hs
    rw [hh_comm] at h4 h5 h8
    rw [term_comm] at h6 h8
    exact ⟨by rwa [f_comm], h3, h2, h4, h5, h6, fun S hS ha hb => h7 S hS hb ha, h8⟩

lemma jn_le (_h : Cfg q 𝓑) (a b : X) {c : ℚ} (hc : ∀ y ∈ inc q 𝓑 a b, term q 𝓑 a b y ≤ c) :
    jn q 𝓑 a b ≤ #(inc q 𝓑 a b) * c := by
  have h1 : jn q 𝓑 a b = ∑ y ∈ inc q 𝓑 a b, term q 𝓑 a b y := by
    refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
    rw [mem_inc, not_or] at hy
    rw [term, ite_eq_right hy.1, ite_eq_right hy.2, add_zero]
  rw [h1, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hc

/-- Inequality (9), the number of transfers: `(q ^ 2 - 3) N ≤ k - 2 q ^ 2 + (k - 2) f`. -/
lemma inc_card (h : Cfg q 𝓑) {a b : X} (hab : a ≠ b) :
    (#(inc q 𝓑 a b) : ℤ) * (q ^ 2 - 3)
      ≤ q ^ 3 + q ^ 2 + q - 2 * q ^ 2 + (q ^ 3 + q ^ 2 + q - 2) * f q 𝓑 a b := by
  have h1 := h.sum_g a b
  have ha : a ∉ inc q 𝓑 a b := fun hy => (h.inc_spec hy).2.1 rfl
  have hb : b ∉ inc q 𝓑 a b := fun hy => (h.inc_spec hy).2.2.1 rfl
  have hb' : a ∉ insert b (inc q 𝓑 a b) := by
    rw [mem_insert, not_or]; exact ⟨hab, ha⟩
  have h2 : ∑ y ∈ insert a (insert b (inc q 𝓑 a b)), g q 𝓑 a b y ≤ ∑ y, g q 𝓑 a b y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => h.g_nonneg hab z
  rw [sum_insert hb', sum_insert hb, g_left, g_right, h1] at h2
  have h3 : (#(inc q 𝓑 a b) : ℤ) * (q ^ 2 - 3) ≤ ∑ y ∈ inc q 𝓑 a b, g q 𝓑 a b y := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun y hy => ?_
    have := (h.inc_spec hy).2.2.2.2.1
    unfold hh at this; unfold g; linarith
  linarith

/-- A core and another transfer together need `f ≥ q ^ 2 - q - 3`. -/
lemma core_and_inc (h : Cfg q 𝓑) {a b y : X} {S : Finset X} (hS : S ∈ coresAt q 𝓑 a b)
    (hy : y ∈ inc q 𝓑 a b) : (q : ℤ) ^ 2 - q - 3 ≤ f q 𝓑 a b := by
  obtain ⟨c, ha, hb⟩ := mem_coresAt.1 hS
  obtain ⟨-, -, -, -, h1, -, h2, -⟩ := h.inc_spec hy
  have h3 := h.core_out_le c (h2 S c ha hb)
  have hsub := through_subset_Q (𝓑 := 𝓑) ha hb
  have h4 : cnt (Q 𝓑 a b) y ≤ cnt (through 𝓑 S) y + #(Q 𝓑 a b \ through 𝓑 S) := by
    refine (card_le_card (t := {B ∈ through 𝓑 S | y ∈ B} ∪ (Q 𝓑 a b \ through 𝓑 S))
      fun B hB => ?_).trans (card_union_le _ _)
    obtain ⟨hB, hyB⟩ := mem_filter.1 hB
    by_cases hBS : B ∈ through 𝓑 S
    · exact mem_union_left _ (mem_filter.2 ⟨hBS, hyB⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hB, hBS⟩)
  have h5 := card_sdiff_add_card_eq_card hsub
  have h6 := core_card_through c
  have h4' : (cnt (Q 𝓑 a b) y : ℤ) ≤ cnt (through 𝓑 S) y + #(Q 𝓑 a b \ through 𝓑 S) := by
    exact_mod_cast h4
  have h5' : (#(Q 𝓑 a b \ through 𝓑 S) : ℤ) + #(through 𝓑 S) = #(Q 𝓑 a b) := by exact_mod_cast h5
  unfold hh at h1
  unfold f
  linarith

/-! ### Transfers to a pair with `f = 1` -/

/-- With `f_{ab} = 1`, a third point occurs often on the blocks of any other source at `ab`. -/
lemma near (_h : Cfg q 𝓑) {a b y₀ y : X} {S : Finset X} (_t : Trans q 𝓑 a y₀ S b)
    (hf : f q 𝓑 a b = 1) :
    (q : ℤ) ^ 2 - hh q 𝓑 a b y - hh q 𝓑 a b y₀ - 1 ≤ g q 𝓑 a y₀ y := by
  have h1 := card_union_add_card_inter (sg 𝓑 a b y) (sg 𝓑 a b y₀)
  have h2 := card_le_card (union_subset (sg_sub 𝓑 a b y) (sg_sub 𝓑 a b y₀))
  have h3 : #(sg 𝓑 a b y ∩ sg 𝓑 a b y₀) ≤ cnt (Q 𝓑 a y₀) y := by
    refine card_le_card fun B hB => ?_
    rw [mem_inter, mem_sg, mem_sg, mem_Q] at hB
    exact mem_filter.2 ⟨mem_Q.2 ⟨hB.1.1.1, hB.1.1.2.1, hB.2.2⟩, hB.1.2⟩
  rw [card_sg, card_sg] at h1
  have h1' : (#(sg 𝓑 a b y ∪ sg 𝓑 a b y₀) : ℤ) + #(sg 𝓑 a b y ∩ sg 𝓑 a b y₀)
      = cnt (Q 𝓑 a b) y + cnt (Q 𝓑 a b) y₀ := by exact_mod_cast h1
  have h2' : (#(sg 𝓑 a b y ∪ sg 𝓑 a b y₀) : ℤ) ≤ #(Q 𝓑 a b) := by exact_mod_cast h2
  have h3' : (#(sg 𝓑 a b y ∩ sg 𝓑 a b y₀) : ℤ) ≤ cnt (Q 𝓑 a y₀) y := by exact_mod_cast h3
  unfold f at hf
  unfold hh g
  linarith

/-- The transfers with third point in `S` are at most `q - 1`. -/
lemma inc_split (h : Cfg q 𝓑) {a b y₀ : X} {S : Finset X} (t : Trans q 𝓑 a y₀ S b) :
    #(inc q 𝓑 a b) ≤ q - 1 + #(inc q 𝓑 a b \ S) := by
  have h1 : inc q 𝓑 a b ⊆ ((S.erase a).erase b) ∪ (inc q 𝓑 a b \ S) := by
    intro y hy
    obtain ⟨-, h2, h3, -⟩ := h.inc_spec hy
    by_cases hyS : y ∈ S
    · exact mem_union_left _ (mem_erase.2 ⟨h3, mem_erase.2 ⟨h2, hyS⟩⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hy, hyS⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : #((S.erase a).erase b) = q - 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨t.ne_left.symm, t.mem⟩), card_erase_of_mem t.sel.left,
      t.sel.card]
    omega
  rwa [h3] at h2

/-- `f = 1`, no core, `q ≥ 4`: at most `q - 1` transfers. -/
lemma jn_one_big (h : Cfg q 𝓑) (hq4 : 4 ≤ q) {a b : X} (hf : f q 𝓑 a b = 1) :
    jn q 𝓑 a b ≤ ((q : ℚ) - 1) * (q ^ 2 + q + 1) := by
  have hq : (4 : ℤ) ≤ q := by exact_mod_cast hq4
  have hn : (0 : ℚ) ≤ (q : ℚ) ^ 2 + q + 1 := by positivity
  have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  suffices hN : #(inc q 𝓑 a b) ≤ q - 1 by
    refine (h.jn_le a b fun y hy => (h.inc_spec hy).2.2.2.2.2.1).trans ?_
    rw [← hq1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hn
  have key : ∀ a b y₀ : X, f q 𝓑 a b = 1 → Sends q 𝓑 a y₀ b → #(inc q 𝓑 a b) ≤ q - 1 := by
    intro a b y₀ hf hs
    obtain ⟨S, t⟩ := h.sends_trans hs
    have hX := h.XX_le_big t.sel hq4 t.big
    have h1 : inc q 𝓑 a b \ S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hy, hyS⟩ := mem_sdiff.1 hy
      have h2 := h.near (y := y) t hf
      have h3 := (h.inc_spec hy).2.2.2.2.1
      have h4 := (h.inc_spec (mem_inc.2 (Or.inl hs))).2.2.2.2.1
      have h5 := single_le_sum (f := fun u => g q 𝓑 a y₀ u) (h.tail_nonneg t.sel)
        (mem_compl.2 hyS)
      rw [h.sum_tail t.sel] at h5
      nlinarith
    have h2 := h.inc_split t
    rwa [h1, card_empty, add_zero] at h2
  rcases (inc q 𝓑 a b).eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · rw [h0, card_empty]; omega
  · rcases mem_inc.1 hy₀ with hs | hs
    · exact key a b y₀ hf hs
    · rw [inc_comm]; exact key b a y₀ (by rwa [f_comm]) hs

/-- `f = 1`, no core, `q = 3`: the table of Section 8, total at most 45. -/
lemma jn_one_three (h : Cfg q 𝓑) (hq3 : q = 3) {a b : X} (hf : f q 𝓑 a b = 1) :
    jn q 𝓑 a b ≤ 45 := by
  have hq : (q : ℤ) = 3 := by exact_mod_cast hq3
  have key : ∀ a b y₀ : X, f q 𝓑 a b = 1 → Sends q 𝓑 a y₀ b →
      (∀ y ∈ inc q 𝓑 a b, hh q 𝓑 a b y₀ ≤ hh q 𝓑 a b y) → jn q 𝓑 a b ≤ 45 := by
    intro a b y₀ hf hs hmin
    obtain ⟨S, t⟩ := h.sends_trans hs
    have h0 := h.inc_split t
    -- the points outside `S` share the tail
    have h1 : (#(inc q 𝓑 a b \ S) : ℤ) * (5 - hh q 𝓑 a b y₀) ≤ 3 + XX q 𝓑 a y₀ S := by
      have h2 := h.sum_tail t.sel
      rw [hq] at h2
      rw [← h2, ← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ (fun u => g q 𝓑 a y₀ u) _ fun y hy => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (fun y hy => mem_compl.2 (mem_sdiff.1 hy).2)
          fun u hu _ => h.tail_nonneg t.sel u hu)
      have h3 := h.near (y := y) t hf
      have h4 := (h.inc_spec (mem_sdiff.1 hy).1).2.2.2.2.1
      rw [hq] at h3
      linarith
    have hN : #(inc q 𝓑 a b) ≤ 2 + #(inc q 𝓑 a b \ S) := by omega
    set N₂ := #(inc q 𝓑 a b \ S)
    have hcap : ∀ c : ℚ, ∀ N : ℕ, 0 ≤ c → (∀ y ∈ inc q 𝓑 a b, term q 𝓑 a b y ≤ c) →
        #(inc q 𝓑 a b) ≤ N → jn q 𝓑 a b ≤ N * c := by
      intro c N hc0 hc hN
      exact (h.jn_le a b hc).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hc0)
    have hle : ∀ c : ℚ, (hh q 𝓑 a b y₀ = 1 ∧ 13 ≤ c) ∨ (hh q 𝓑 a b y₀ = 2 ∧ 10 ≤ c) ∨
        (hh q 𝓑 a b y₀ = 3 ∧ 9 ≤ c) → ∀ y ∈ inc q 𝓑 a b, term q 𝓑 a b y ≤ c := by
      intro c hc y hy
      have h2 := hmin y hy
      rcases (h.inc_spec hy).2.2.2.2.2.2.2 hq3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hc with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
        linarith
    have hho := t.hh_eq
    rcases t.surplus_three h hq3 with ⟨h2, -, h3⟩ | ⟨h2, -, h3⟩ | ⟨h2, -, h3⟩
    · rw [← hho] at h2
      rw [h2] at h1
      have := hcap 13 3 (by norm_num) (hle 13 (Or.inl ⟨h2, le_rfl⟩)) (by omega)
      norm_num at this; linarith
    · rw [← hho] at h2
      rw [h2] at h1
      have := hcap 10 4 (by norm_num) (hle 10 (Or.inr (Or.inl ⟨h2, le_rfl⟩))) (by omega)
      norm_num at this; linarith
    · rw [← hho] at h2
      rw [h2] at h1
      have := hcap 9 5 (by norm_num) (hle 9 (Or.inr (Or.inr ⟨h2, le_rfl⟩))) (by omega)
      norm_num at this; linarith
  rcases (inc q 𝓑 a b).eq_empty_or_nonempty with h0 | hne
  · have := h.jn_le a b (c := 0) fun y hy => by rw [h0] at hy; exact absurd hy (notMem_empty y)
    rw [mul_zero] at this; linarith
  · obtain ⟨y₀, hy₀, hmin⟩ := exists_min_image _ (fun y => hh q 𝓑 a b y) hne
    rcases mem_inc.1 hy₀ with hs | hs
    · exact key a b y₀ hf hs hmin
    · rw [jn_comm]
      refine key b a y₀ (by rwa [f_comm]) hs fun y hy => ?_
      rw [hh_comm q 𝓑 b a, hh_comm q 𝓑 b a]
      exact hmin y (by rwa [inc_comm])

end Cfg

end LineDeletion
