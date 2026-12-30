import DotLean001.ThreeLineBounds
namespace DotLean001
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem bad_three_8 : (badThree 8 4).card=0 := by decide
theorem three_lines_8 (S : Sig) (hS : S∈typedChoices 8) :
   4≤(threeLines S).card := three_line_bound_from_empty 8 4 bad_three_8 S hS
#print axioms three_lines_8
end DotLean001
