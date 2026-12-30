import DotLean001.TypedSearch
namespace DotLean001
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem choices6_count : (typedChoices 6).card = 286 := by decide
#print axioms choices6_count
end DotLean001
