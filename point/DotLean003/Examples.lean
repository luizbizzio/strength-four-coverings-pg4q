import DotLean003.Final
namespace DotLean003
open DotLean002

theorem C340_exact : coveringNumber 340 85 4 = 341 := by
  have hpp : IsPrimePow (4:ℕ) := ⟨2,2,Nat.prime_iff.mp Nat.prime_two,by decide,by decide⟩
  exact C_strength4_exact 4 (by decide) hpp

#print axioms C340_exact
end DotLean003
