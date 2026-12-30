import Mathlib
namespace DotLean001
def partitions (fuel cap rem : Nat) : List (List Nat) :=
  if rem = 0 then [[]] else
    match fuel with
    | 0 => []
    | f+1 => (List.range (min cap rem+1)).flatMap (fun g =>
      if g=0 then [] else (partitions f g (rem-g)).map (List.cons g))

def admissibleProfiles : List (List Nat) :=
  (partitions 22 9 22).filter (fun p => 146 ≤ (p.map (fun g => g*g)).sum)

-- The count checks a recursively defined enumeration. Completeness must be separately proved.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem admissible_profile_count : admissibleProfiles.length = 27 := by
  decide

#print axioms admissible_profile_count
end DotLean001
