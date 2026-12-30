import DotLean001.ThreeLineBounds
namespace DotLean001
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem bad_three_6 : (badThree 6 6).card=0 := by decide
theorem three_lines_6 (S : Sig) (hS : S∈typedChoices 6) :
   6≤(threeLines S).card := three_line_bound_from_empty 6 6 bad_three_6 S hS
#print axioms three_lines_6
end DotLean001
