import DotLean001.Upper
import DotLean001.Minimum
namespace DotLean001
theorem C120_upper : coveringNumber 120 40 4 ≤ 121 := by
  obtain ⟨B,hB⟩ := explicit_upper
  exact Nat.sInf_le (show 121 ∈ {b : ℕ | ∃ B : Fin b → Finset (Fin 120), Covers 120 40 4 b B} from ⟨B,hB⟩)
theorem C120_lower : 120 ≤ coveringNumber 120 40 4 := by
  obtain ⟨B,hB⟩ := explicit_upper
  have hmem : 121 ∈ {b : ℕ | ∃ B : Fin b → Finset (Fin 120), Covers 120 40 4 b B} := ⟨B,hB⟩
  have hmin : coveringNumber 120 40 4 ∈ {b : ℕ | ∃ B : Fin b → Finset (Fin 120), Covers 120 40 4 b B} := Nat.sInf_mem ⟨121,hmem⟩
  obtain ⟨C,hC⟩ := hmin
  exact covering_ge_120 C hC
#print axioms C120_upper
#print axioms C120_lower
end DotLean001
