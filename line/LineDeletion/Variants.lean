/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

The lower bound in the form of Section 1 of PROOF.md: blocks may be repeated (an indexed family) and
may have fewer points.
-/
import LineDeletion.Statement

namespace LineDeletion

/-- The lower bound for a family `B i` of blocks with at most `q ^ 3 + q ^ 2 + q` points;
repetitions are allowed. -/
theorem lower_bound_family (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 4 + q ^ 3 + q ^ 2)
    (ι : Type*) [Fintype ι] (B : ι → Finset X)
    (hsize : ∀ i, (B i).card ≤ q ^ 3 + q ^ 2 + q)
    (hcover : ∀ T : Finset X, T.card = 4 → ∃ i, T ⊆ B i) :
    q ^ 4 + q ^ 3 + q ^ 2 + q + 1 ≤ Fintype.card ι := by
  classical
  have hk : q ^ 3 + q ^ 2 + q ≤ Fintype.card X := by
    rw [hX]
    have := Nat.le_self_pow (n := 4) (by norm_num) q
    omega
  choose C hBC hC using fun i => Finset.exists_superset_card_eq (hsize i) hk
  refine (lower_bound q hq X hX (Finset.univ.image C) (fun D hD => ?_) fun T hT => ?_).trans
    Finset.card_image_le
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
    exact hC i
  · obtain ⟨i, hi⟩ := hcover T hT
    exact ⟨C i, Finset.mem_image_of_mem C (Finset.mem_univ i), hi.trans (hBC i)⟩

end LineDeletion
