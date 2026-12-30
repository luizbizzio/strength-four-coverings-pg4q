/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 4 of PROOF.md, applied to a source: the short signatures form a projective plane on the
blocks through the pair, and inequality (6) for the number of short points of a line.
-/
import LineDeletion.Source
import LineDeletion.Plane

set_option linter.unusedSectionVars false

namespace LineDeletion

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The signature of `z`: the blocks through `x`, `y` and `z`. -/
def sg (𝓑 : Finset (Finset X)) (x y z : X) : Finset (Finset X) := {B ∈ Q 𝓑 x y | z ∈ B}

/-- The short points: those with a signature of size `q + 1`. -/
def ZZ (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : Finset X := {z | cnt (Q 𝓑 x y) z = q + 1}

/-- The lines: the different short signatures. -/
def LL (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : Finset (Finset (Finset X)) :=
  (ZZ q 𝓑 x y).image (sg 𝓑 x y)

/-- The short points on the line `L`; their number is `m_L`. -/
def on (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) (L : Finset (Finset X)) : Finset X :=
  {z ∈ ZZ q 𝓑 x y | sg 𝓑 x y z = L}

lemma card_sg (𝓑 : Finset (Finset X)) (x y z : X) : #(sg 𝓑 x y z) = cnt (Q 𝓑 x y) z := rfl

lemma sg_sub (𝓑 : Finset (Finset X)) (x y z : X) : sg 𝓑 x y z ⊆ Q 𝓑 x y := filter_subset _ _

lemma mem_sg {𝓑 : Finset (Finset X)} {x y z : X} {B : Finset X} :
    B ∈ sg 𝓑 x y z ↔ B ∈ Q 𝓑 x y ∧ z ∈ B := mem_filter

lemma mem_ZZ {q : ℕ} {𝓑 : Finset (Finset X)} {x y z : X} :
    z ∈ ZZ q 𝓑 x y ↔ cnt (Q 𝓑 x y) z = q + 1 := by simp [ZZ]

lemma cnt_eq_inter {𝓑 : Finset (Finset X)} {x y : X} {L : Finset (Finset X)}
    (hL : L ⊆ Q 𝓑 x y) (u : X) : cnt L u = #(L ∩ sg 𝓑 x y u) := by
  unfold cnt; congr 1; ext B
  simp only [mem_filter, mem_inter, mem_sg]
  exact ⟨fun h => ⟨h.1, hL h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)} {x y : X} {S : Finset X}

lemma LL_sub {L : Finset (Finset X)} (hL : L ∈ LL q 𝓑 x y) : L ⊆ Q 𝓑 x y := by
  obtain ⟨z, -, rfl⟩ := mem_image.1 hL
  exact sg_sub _ _ _ _

lemma LL_card {L : Finset (Finset X)} (hL : L ∈ LL q 𝓑 x y) : #L = q + 1 := by
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hL
  exact mem_ZZ.1 hz

/-- Every line meets every signature. -/
lemma cnt_line_pos (h : Cfg q 𝓑) {L : Finset (Finset X)} (hL : L ∈ LL q 𝓑 x y) (u : X) :
    1 ≤ cnt L u := by
  obtain ⟨z, -, rfl⟩ := mem_image.1 hL
  obtain ⟨B, hB, hx, hy, hz, hu⟩ := h.cover4 x y z u
  exact card_pos.2 ⟨B, mem_filter.2 ⟨mem_sg.2 ⟨mem_Q.2 ⟨hB, hx, hy⟩, hz⟩, hu⟩⟩

/-- The points are the selected ones, the tail and the short ones. -/
lemma split_points (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) (hX : XX q 𝓑 x y S < q ^ 2) :
    Disjoint S (TT q 𝓑 x y S) ∧ Disjoint (S ∪ TT q 𝓑 x y S) (ZZ q 𝓑 x y) ∧
      (S ∪ TT q 𝓑 x y S) ∪ ZZ q 𝓑 x y = univ := by
  have hZ : ∀ u, u ∈ ZZ q 𝓑 x y ↔ g q 𝓑 x y u = 0 := by
    intro u; rw [mem_ZZ]; unfold g; omega
  have hpos : ∀ u ∈ S, 0 < g q 𝓑 x y u := by
    intro u hu
    have := om_le_XX hS hu
    unfold om at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [disjoint_left]; intro u hu hu'
    exact (mem_compl.1 (mem_filter.1 hu').1) hu
  · rw [disjoint_left]; intro u hu hu'
    rw [hZ] at hu'
    rcases mem_union.1 hu with h1 | h1
    · have := hpos u h1; omega
    · have := (mem_filter.1 h1).2; omega
  · ext u
    simp only [mem_union, mem_univ, iff_true]
    by_cases h1 : u ∈ S
    · exact Or.inl (Or.inl h1)
    · have h2 := h.g_nonneg hS.ne u
      rcases h2.eq_or_lt with h3 | h3
      · exact Or.inr ((hZ u).2 h3.symm)
      · exact Or.inl (Or.inr (mem_filter.2 ⟨mem_compl.2 h1, h3⟩))

lemma sum_split (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) (hX : XX q 𝓑 x y S < q ^ 2) (F : X → ℤ) :
    ∑ u, F u = ∑ u ∈ S, F u + ∑ u ∈ TT q 𝓑 x y S, F u + ∑ u ∈ ZZ q 𝓑 x y, F u := by
  obtain ⟨h1, h2, h3⟩ := h.split_points hS hX
  rw [← h3, sum_union h2, sum_union h1]

lemma card_ZZ (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) (hX : XX q 𝓑 x y S < q ^ 2) :
    (#(ZZ q 𝓑 x y) : ℤ) = q ^ 4 + q ^ 3 + q ^ 2 - (q + 1) - #(TT q 𝓑 x y S) := by
  have h1 := h.sum_split hS hX fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [card_univ, h.cardX, hS.card] at h1
  push_cast at h1
  linarith

/-- The incidences of a line with the short points. -/
lemma sum_line (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S) (hX : XX q 𝓑 x y S < q ^ 2)
    {L : Finset (Finset X)} (hL : L ∈ LL q 𝓑 x y) :
    ∑ u ∈ ZZ q 𝓑 x y, (cnt L u : ℤ) ≤ #(ZZ q 𝓑 x y) + q ^ 3 + XX q 𝓑 x y S ∧
    (#(ZZ q 𝓑 x y) : ℤ) + q ^ 3 - q * #(TT q 𝓑 x y S) ≤ ∑ u ∈ ZZ q 𝓑 x y, (cnt L u : ℤ) := by
  have h1 := h.sum_split hS hX fun u => (cnt L u : ℤ)
  have hLc := LL_card hL
  rw [h.sum_cnt_Q ((LL_sub hL).trans (Q_sub 𝓑 x y)), hLc] at h1
  have hQ : (#(Q 𝓑 x y) : ℤ) = q ^ 2 + q + 1 := by have := hS.tight; unfold f at this; linarith
  -- the selected points
  have s1 : ∑ u ∈ S, (cnt L u : ℤ) ≤ (q + 1) * (q + 1) := by
    have := sum_le_card_nsmul S (fun u => (cnt L u : ℤ)) (q + 1) fun u _ => by
      have := cnt_le_card L u; rw [hLc] at this; exact_mod_cast this
    rwa [hS.card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
  have s2 : ((q : ℤ) + 1) * (q + 1) - XX q 𝓑 x y S ≤ ∑ u ∈ S, (cnt L u : ℤ) := by
    have e : ((q : ℤ) + 1) * (q + 1) - XX q 𝓑 x y S = ∑ u ∈ S, ((q : ℤ) + 1 - om q 𝓑 x y u) := by
      rw [sum_sub_distrib, sum_const, hS.card, nsmul_eq_mul]; push_cast; rfl
    rw [e]
    refine sum_le_sum fun u _ => ?_
    have h2 := cnt_om q 𝓑 x y u
    have h3 : #(Q 𝓑 x y) + cnt L u = #(Q 𝓑 x y ∪ sg 𝓑 x y u) + cnt L u := by
      rw [union_eq_left.2 (sg_sub 𝓑 x y u)]
    have h4 := card_union_add_card_inter L (sg 𝓑 x y u)
    have h5 := card_le_card (union_subset (LL_sub hL) (sg_sub 𝓑 x y u))
    rw [← cnt_eq_inter (LL_sub hL), hLc, card_sg] at h4
    have h6 : ((q + 1 + cnt (Q 𝓑 x y) u : ℕ) : ℤ) ≤ #(Q 𝓑 x y) + cnt L u := by
      rw [← h4]; push_cast; linarith [(Nat.cast_le (α := ℤ)).2 h5]
    push_cast at h6
    linarith
  -- the tail
  have t1 : (#(TT q 𝓑 x y S) : ℤ) ≤ ∑ u ∈ TT q 𝓑 x y S, (cnt L u : ℤ) := by
    have := card_nsmul_le_sum (TT q 𝓑 x y S) (fun u => (cnt L u : ℤ)) 1 fun u _ => by
      exact_mod_cast h.cnt_line_pos hL u
    rwa [nsmul_eq_mul, mul_one] at this
  have t2 : ∑ u ∈ TT q 𝓑 x y S, (cnt L u : ℤ) ≤ #(TT q 𝓑 x y S) * (q + 1) := by
    have := sum_le_card_nsmul (TT q 𝓑 x y S) (fun u => (cnt L u : ℤ)) (q + 1) fun u _ => by
      have := cnt_le_card L u; rw [hLc] at this; exact_mod_cast this
    rwa [nsmul_eq_mul] at this
  have h3 := h.card_ZZ hS hX
  push_cast at h1
  constructor
  · linarith
  · linarith

/-- Section 4 of PROOF.md: the short signatures of a source form a projective plane. -/
theorem src_plane (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S)
    (hs : #(TT q 𝓑 x y S) + XX q 𝓑 x y S < (q : ℤ) ^ 2 - 1) :
    IsPlane q (Q 𝓑 x y) (LL q 𝓑 x y) := by
  have hq := h.hqz
  have h0 := XX_nonneg hS
  have hX : XX q 𝓑 x y S < q ^ 2 := by
    have : (0 : ℤ) ≤ #(TT q 𝓑 x y S) := by positivity
    linarith
  have hQ : (#(Q 𝓑 x y) : ℤ) = q ^ 2 + q + 1 := by have := hS.tight; unfold f at this; linarith
  have hZ := h.card_ZZ hS hX
  -- the load of a block
  have hload : ∀ i ∈ Q 𝓑 x y, #{u ∈ ZZ q 𝓑 x y | i ∈ sg 𝓑 x y u} = #(ZZ q 𝓑 x y ∩ i) := by
    intro i hi
    congr 1; ext u
    simp only [mem_filter, mem_inter, mem_sg, hi, true_and]
  refine isPlane_image (by exact_mod_cast hQ) ?_ (fun z _ => sg_sub 𝓑 x y z)
    (fun z hz => mem_ZZ.1 hz) (fun z _ u _ => ?_) ((q : ℚ) ^ 3 + (XX q 𝓑 x y S : ℚ)) ?_ ?_
  · rw [← card_pos]
    have : (0 : ℤ) < #(ZZ q 𝓑 x y) := by rw [hZ]; nlinarith [pow_pos (show (0 : ℤ) < q by linarith) 3]
    exact_mod_cast this
  · obtain ⟨B, hB, hx, hy, hz, hu⟩ := h.cover4 x y z u
    exact ⟨B, mem_inter.2 ⟨mem_sg.2 ⟨mem_Q.2 ⟨hB, hx, hy⟩, hz⟩,
      mem_sg.2 ⟨mem_Q.2 ⟨hB, hx, hy⟩, hu⟩⟩⟩
  · intro z hz
    have hL : sg 𝓑 x y z ∈ LL q 𝓑 x y := mem_image_of_mem _ hz
    have h1 := (h.sum_line hS hX hL).1
    rw [← Nat.cast_sum, sum_cnt] at h1
    rw [← Nat.cast_sum, sum_congr rfl fun i hi => hload i (sg_sub _ _ _ _ hi)]
    have h2 : (((∑ i ∈ sg 𝓑 x y z, #(ZZ q 𝓑 x y ∩ i) : ℕ) : ℤ) : ℚ)
        ≤ ((#(ZZ q 𝓑 x y) + q ^ 3 + XX q 𝓑 x y S : ℤ) : ℚ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  · intro i hi
    rw [hload i hi]
    have h1 := h.sum_split hS hX fun u => if u ∈ i then 1 else 0
    simp only [sum_boole, filter_mem_eq_inter, univ_inter] at h1
    have h2 := h.sizez (mem_Q.1 hi).1
    have h3 : (#(S ∩ i) : ℤ) ≤ q + 1 := by
      have := card_le_card (inter_subset_left : S ∩ i ⊆ S)
      rw [hS.card] at this; exact_mod_cast this
    have h4 : (#(TT q 𝓑 x y S ∩ i) : ℤ) ≤ #(TT q 𝓑 x y S) := by
      exact_mod_cast card_le_card inter_subset_left
    have h5 : (q : ℤ) ^ 3 + XX q 𝓑 x y S < #(ZZ q 𝓑 x y ∩ i) := by linarith
    exact_mod_cast h5

/-- Inequality (6): `q ^ 2 - t ≤ m_L` and `q m_L ≤ q ^ 3 + X`. -/
theorem on_bounds (h : Cfg q 𝓑) (hS : Sel q 𝓑 x y S)
    (hs : #(TT q 𝓑 x y S) + XX q 𝓑 x y S < (q : ℤ) ^ 2 - 1) {L : Finset (Finset X)}
    (hL : L ∈ LL q 𝓑 x y) :
    (q : ℤ) ^ 2 - #(TT q 𝓑 x y S) ≤ #(on q 𝓑 x y L) ∧
      q * (#(on q 𝓑 x y L) : ℤ) ≤ q ^ 3 + XX q 𝓑 x y S := by
  have hq := h.hqz
  have hP := h.src_plane hS hs
  have h0 := XX_nonneg hS
  have hX : XX q 𝓑 x y S < q ^ 2 := by
    have : (0 : ℤ) ≤ #(TT q 𝓑 x y S) := by positivity
    linarith
  have h1 : ∑ u ∈ ZZ q 𝓑 x y, (cnt L u : ℤ) = #(ZZ q 𝓑 x y) + q * #(on q 𝓑 x y L) := by
    have e : ∀ u ∈ ZZ q 𝓑 x y, (cnt L u : ℤ) = 1 + q * if sg 𝓑 x y u = L then 1 else 0 := by
      intro u hu
      rw [cnt_eq_inter (LL_sub hL)]
      split_ifs with huL
      · rw [huL, inter_self, LL_card hL]; push_cast; ring
      · rw [hP.meet L hL _ (mem_image_of_mem _ hu) (Ne.symm huL)]; norm_num
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_boole]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rfl
  obtain ⟨h2, h3⟩ := h.sum_line hS hX hL
  rw [h1] at h2 h3
  refine ⟨?_, by linarith⟩
  refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < q by linarith)
  linarith

end Cfg

end LineDeletion
