import DotLean002.Foundation

namespace DotLean003
open Finset
open scoped BigOperators

def r (q : ℕ) : ℕ := q^2+q+1
def k (q : ℕ) : ℕ := q * r q + 1
def v (q : ℕ) : ℕ := q * k q

theorem k_expansion (q : ℕ) : k q = q^3+q^2+q+1 := by
  unfold k r
  ring

theorem v_expansion (q : ℕ) : v q = q^4+q^3+q^2+q := by
  rw [v,k_expansion]
  ring

theorem k_pos (q : ℕ) : 0 < k q := by unfold k; omega

theorem k_ge_four {q : ℕ} (hq : 3 ≤ q) : 4 ≤ k q := by
  have hr : 1 ≤ r q := by unfold r; omega
  have hm := Nat.mul_le_mul_left q hr
  unfold k
  omega

theorem k_le_v {q : ℕ} (hq : 1 ≤ q) : k q ≤ v q := by
  unfold v
  simpa using Nat.mul_le_mul_right (k q) hq

theorem counts_nonempty {q : ℕ} (hq : 3 ≤ q) :
    ({b : ℕ | ∃ B : Fin b → Finset (Fin (v q)), DotLean002.Covers (v q) (k q) 4 b B}).Nonempty :=
  DotLean002.covering_counts_nonempty (k_ge_four hq) (k_le_v (by omega))

#print axioms counts_nonempty
end DotLean003
