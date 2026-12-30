import DotLean001.Profile
namespace DotLean001

def profileGap (p : List Nat) : Int := 118-(p.length : Int)-3*(38-(p.count 9 : Int))
def exactProfiles : List (List Nat) := [
 [9,9,4], [9,9,3,1], [9,9,2,2], [9,9,2,1,1], [9,9,1,1,1,1],
 [9,8,5], [9,8,4,1], [9,8,3,2], [9,8,3,1,1], [9,8,2,2,1], [9,8,2,1,1,1], [9,8,1,1,1,1,1],
 [9,7,5,1], [9,7,6], [8,8,6], [8,7,7], [9,6,6,1], [8,8,5,1],
 [9,7,4,2], [9,7,4,1,1], [9,7,3,3], [9,6,5,2], [8,8,4,2], [8,8,4,1,1], [8,8,3,3], [8,7,6,1], [7,7,7,1]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_profile_set : admissibleProfiles.toFinset = exactProfiles.toFinset := by decide
theorem exact_profile_gap :
 (exactProfiles.filter (fun p => profileGap p=0)).toFinset =
 ([[9,8,1,1,1,1,1],[8,8,5,1],[8,8,4,2],[8,8,3,3],[8,7,6,1],[7,7,7,1]] : List (List Nat)).toFinset ∧
 (exactProfiles.filter (fun p => profileGap p<0)).toFinset =
 ([[8,8,4,1,1]] : List (List Nat)).toFinset := by decide
#print axioms exact_profile_set
#print axioms exact_profile_gap
end DotLean001
