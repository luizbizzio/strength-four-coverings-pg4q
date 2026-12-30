import DotLean001.TypedSearch
namespace DotLean001
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem choices5_count : (typedChoices 5).card = 702 := by decide
#print axioms choices5_count
end DotLean001
