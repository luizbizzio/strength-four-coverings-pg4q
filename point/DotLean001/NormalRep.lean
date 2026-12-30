import DotLean001.Geometry
namespace DotLean001
def normalCodes : Array Nat := #[1,3,4,5,9,10,11,12,13,14,15,16,17,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161]
theorem normalCodes_size : normalCodes.size = 121 := by decide
def vecCode (c : Nat) : V := fun j => ((c / 3^(4-j.val) % 3 : Nat) : ZMod 3)
def normal (i : Fin 121) : V :=
  vecCode (normalCodes[i.val]'(by rw [normalCodes_size]; exact i.isLt))
def pointVec (x : Point) : V := normal ⟨x.val+1, by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalizes : ∀ v : V, v ≠ 0 → ∃ i : Fin 121, normal i = v ∨ normal i = -v := by
  decide
#print axioms normalizes
end DotLean001
