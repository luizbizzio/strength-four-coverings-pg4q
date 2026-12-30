import DotLean001.ProfileClassification
open Finset
namespace DotLean001

def profileContribution (p : List Nat) : Int :=
  ((Int.ofNat ((p.map (fun g : Nat => g*g)).sum))-146)/2
def minThreeLines (p : List Nat) : Int :=
  if 7∈p ∨ 6∈p then 6 else if 8∈p then 4 else 0

-- The line bound is a hypothesis of this finite classification, not
-- claimed as a theorem about actual links here.
def survivingProfiles : List (List Nat) :=
  exactProfiles.filter (fun p => decide (profileContribution p≤13-minThreeLines p))

def coreProfiles : List (List Nat) := [[9,9,3,1],[9,9,2,2],[9,9,2,1,1],[9,9,1,1,1,1]]
def typeAProfiles : List (List Nat) :=
 [[9,8,4,1],[9,8,3,2],[9,8,3,1,1],[9,8,2,2,1],[9,8,2,1,1,1],[9,8,1,1,1,1,1]]
def ordinaryProfiles : List (List Nat) :=
 [[9,7,4,2],[9,7,4,1,1],[9,7,3,3],[9,6,5,2],[8,8,4,2],[8,8,4,1,1],[8,8,3,3],[8,7,6,1],[7,7,7,1]]
def specialProfiles : List (List Nat) := [[9,7,5,1],[9,6,6,1],[8,8,5,1]]

theorem excluded_profiles_exact :
    ((exactProfiles.filter (fun p => decide (13-minThreeLines p<profileContribution p))).toFinset) =
      ([[9,9,4],[9,8,5],[9,7,6],[8,8,6],[8,7,7]] : List (List Nat)).toFinset := by decide

theorem survivor_classes_exact : survivingProfiles.toFinset =
    (coreProfiles++typeAProfiles++ordinaryProfiles++specialProfiles).toFinset := by decide

theorem core_profile_numeric : ∀ p∈coreProfiles,
    10≤profileContribution p ∧ profileContribution p≤13 := by decide
theorem type_a_numeric : ∀ p∈typeAProfiles, profileContribution p≤8 := by decide
theorem ordinary_numeric : ∀ p∈ordinaryProfiles, profileContribution p≤2 := by decide
theorem type_b_numeric : profileContribution [9,7,5,1]=5 := by decide

#print axioms excluded_profiles_exact
#print axioms survivor_classes_exact
#print axioms ordinary_numeric
end DotLean001
