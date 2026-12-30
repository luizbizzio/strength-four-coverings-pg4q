import DotLean001.TypedSearch
namespace DotLean001
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem choices8_count : (typedChoices 8).card = 13 := by decide
#print axioms choices8_count
end DotLean001
