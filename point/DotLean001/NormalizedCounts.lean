import DotLean001.RestrictedSearch
import DotLean001.TreeCert6
import DotLean001.TreeCert5
open Finset
namespace DotLean001
def normalizedPrefix9751 : Finset PairSig := {({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,9,10})}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem normalized_count_9751 : (restrictedIndex normalizedPrefix9751 5 1).card=135 := by
  rw [restricted_tree_count _ _ certifiedTree5 orderedTree5 (by rw [expandTree5,code_certificate5])]
  decide
#print axioms normalized_count_9751
def normalizedPrefix9661 : Finset PairSig := {({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,9}),({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,10})}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem normalized_count_9661 : (restrictedIndex normalizedPrefix9661 6 1).card=90 := by
  rw [restricted_tree_count _ _ certifiedTree6 orderedTree6 (by rw [expandTree6,code_certificate6])]
  decide
#print axioms normalized_count_9661
def normalizedPrefix8851 : Finset PairSig := {({0,1,2,3,4,5,6,7,8,9,10,11},{0,1,2,3,4,5,6,7,8,9,10,11}),({0,1,2,3,4,5,6,7,8,9,10,11},{0,1,2,3,4,5,6,7,8,9,10,12})}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem normalized_count_8851 : (restrictedIndex normalizedPrefix8851 5 1).card=135 := by
  rw [restricted_tree_count _ _ certifiedTree5 orderedTree5 (by rw [expandTree5,code_certificate5])]
  decide
#print axioms normalized_count_8851
end DotLean001
