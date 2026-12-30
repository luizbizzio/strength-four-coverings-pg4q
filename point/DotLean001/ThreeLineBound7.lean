import DotLean001.ThreeLineBounds
namespace DotLean001
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem bad_three_7 : (badThree 7 6).card=0 := by decide
theorem three_lines_7 (S : Sig) (hS : S∈typedChoices 7) :
   6≤(threeLines S).card := three_line_bound_from_empty 7 6 bad_three_7 S hS
#print axioms three_lines_7
end DotLean001
