import DotLean003.Final
import DotLean003.Q3Bridge
namespace DotLean003
open DotLean002

/-- Prime-power equality including order three via the actual C120 theorem. -/
theorem C_strength4_exact_all (q : ℕ) (hq : 3 ≤ q) (hp : IsPrimePow q) :
    coveringNumber (q^4+q^3+q^2+q) (q^3+q^2+q+1) 4 =
      q^4+q^3+q^2+q+1 := by
  by_cases h : q=3
  · subst q
    change coveringNumber (v 3) (k 3) 4 = v 3+1
    exact strength4_q3_exact
  · exact C_strength4_exact q (by omega) hp

#print axioms C_strength4_exact_all
#check @C_strength4_exact_all
#print DotLean001.Covers
#print DotLean001.coveringNumber
end DotLean003
