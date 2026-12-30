import DotLean003.RowPointGlobal
import DotLean003.UpperConstruction
namespace DotLean003.RowPointGlobal
open DotLean002
/-- Equality by the row-based lower bound for every prime power of order at least four. -/
theorem C_strength4_exact_ge4_row (q : ℕ) (hq : 4 ≤ q) (hp : IsPrimePow q) :
    coveringNumber (q^4+q^3+q^2+q) (q^3+q^2+q+1) 4 =
      q^4+q^3+q^2+q+1 :=
  le_antisymm (C_strength4_upper q (by omega) hp) (C_strength4_lower_expanded_row q hq)
#print axioms C_strength4_exact_ge4_row
#check @C_strength4_exact_ge4_row
end DotLean003.RowPointGlobal
