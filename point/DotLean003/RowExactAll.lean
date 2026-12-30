import DotLean003.RowPointGlobal
import DotLean003.Q3Bridge
import DotLean003.UpperConstruction
namespace DotLean003.RowPointGlobal
open DotLean002
/-- Prime-power equality including q=3, with the row ending for all q≥4. -/
theorem C_strength4_exact_all_row (q : ℕ) (hq : 3 ≤ q) (hp : IsPrimePow q) :
    coveringNumber (q^4+q^3+q^2+q) (q^3+q^2+q+1) 4 =
      q^4+q^3+q^2+q+1 := by
  by_cases he : q=3
  · subst q
    change coveringNumber (v 3) (k 3) 4 = v 3+1
    exact strength4_q3_exact
  · exact le_antisymm (C_strength4_upper q hq hp) (C_strength4_lower_expanded_row q (by omega))
#print axioms C_strength4_exact_all_row
#check @C_strength4_exact_all_row
end DotLean003.RowPointGlobal
