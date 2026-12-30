import Mathlib
namespace DotLean001
def planeLines : List Nat :=
 [1170,113,2584,4372,15,4674,2338,7169,1352,1572,897,2244,4264]
def bits13 (m : Nat) : Nat := ((List.range 13).filter (fun i => m.testBit i)).length
def lineExcess (l m : Nat) : Int := (bits13 (l &&& m) : Int)-1
def validMask (g m : Nat) : Bool :=
  bits13 m == 4+g && planeLines.all (fun l => (l &&& m) != 0)
def lineIntegral (a b c : Nat) : Bool :=
  planeLines.all fun l => (34-lineExcess l a-lineExcess l b-lineExcess l c) % 3 == 0
def representativeBucket : List Nat :=
 (List.range 8192).filter (fun c => validMask 1 c && lineIntegral 2047 6271 c)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem representative_prefix_masks : validMask 7 2047 = true ∧ validMask 5 6271 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem representative_bucket_count : representativeBucket.length = 9 := by decide
#print axioms representative_bucket_count
end DotLean001
