import DotLean003.Parameters
import DotLean001.C120Exact

namespace DotLean003

/-- The original C120 theorem and the present family use precisely the same
indexed-block covering predicate, including the requirement to cover every
t-element subset of the point universe. -/
theorem covers_eq_c120 (v k t b : ℕ) (B : Fin b → Finset (Fin v)) :
    DotLean002.Covers v k t b B = DotLean001.Covers v k t b B :=
  rfl

/-- The two definitions of the minimum over feasible block counts are
definitionally equal for all parameters, not just the order-three instance. -/
theorem coveringNumber_eq_c120 (v k t : ℕ) :
    DotLean002.coveringNumber v k t = DotLean001.coveringNumber v k t :=
  rfl

/-- The order-three branch invokes the actual previously proved C120 theorem
on the identical covering-number definition. -/
theorem strength4_q3_exact :
    DotLean002.coveringNumber (v 3) (k 3) 4 = v 3 + 1 := by
  change DotLean001.coveringNumber 120 40 4 = 121
  exact DotLean001.C120_exact

#print axioms strength4_q3_exact
#print axioms covers_eq_c120
#print axioms coveringNumber_eq_c120
#check @strength4_q3_exact
end DotLean003
