import DotLean003.FinalFromCapacities
import DotLean003.FinalPointCapacity
import DotLean003.UpperConstruction

namespace DotLean003
open Finset DotLean002
open FinalAllocation

/-- No hypothetical square indexed cover at any integer order q≥4:
all capacities are constructed from actual four-set coverage. -/
theorem no_strength4_square_cover {q : ℕ} (hq : 4 ≤ q)
    (B : Spectral.Family q) (cover : Covers (v q) (k q) 4 (v q) B) : False := by
  classical
  let h := square_regular hq B cover
  let R : Plan B := routeFor hq B h cover
  have hPt := actual_point_capacity hq B h cover R
  exact no_diagonal_from_point_capacity hq B cover R hPt.1 hPt.2

/-- The unrestricted integer-q lower bound of Theorem 1.1. -/
theorem C_strength4_lower (q : ℕ) (hq : 4 ≤ q) :
    q*k q+1 ≤ coveringNumber (q*k q) (k q) 4 := by
  exact lower_from_no_diagonal (by omega : 3≤q) (no_strength4_square_cover hq)

theorem C_strength4_lower_expanded (q : ℕ) (hq : 4 ≤ q) :
    q^4+q^3+q^2+q+1 ≤ coveringNumber (q^4+q^3+q^2+q) (q^3+q^2+q+1) 4 := by
  have h := C_strength4_lower q hq
  change v q+1 ≤ coveringNumber (v q) (k q) 4 at h
  simpa only [v_expansion,k_expansion] using h

/-- Equality in the point-deletion family for all prime powers of order ≥4. -/
theorem C_strength4_exact (q : ℕ) (hq : 4≤q) (hp : IsPrimePow q) :
    coveringNumber (q^4+q^3+q^2+q) (q^3+q^2+q+1) 4 =
      q^4+q^3+q^2+q+1 :=
  le_antisymm (C_strength4_upper q (by omega) hp) (C_strength4_lower_expanded q hq)

#print axioms C_strength4_lower
#print axioms C_strength4_lower_expanded
#print axioms C_strength4_exact
end DotLean003
