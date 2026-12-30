import DotLean001.TypedLocalPairs
namespace DotLean001
def typedOrbit9661 : List (Prefix×Sig) := [((({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,9}),{0,1,2,3,4,5,6,7,8,9}),{0,1,4,7,10}),((({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,9}),{0,1,2,3,4,5,6,10,11,12}),{0,1,4,7,10}),((({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,10}),{0,1,2,3,4,5,6,9,11,12}),{0,1,4,7,10}),((({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,10}),{0,1,2,3,4,5,6,9,11,12}),{0,2,5,9,10}),((({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,10}),{0,1,2,3,4,5,6,9,11,12}),{0,2,6,7,11}),((({0,1,2,3,4,5,6,7,8,9,10,11,12},{0,1,2,3,4,5,6,7,8,10}),{0,1,2,3,4,5,6,9,11,12}),{0,3,4,9,11})]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem typed_orbit_9661_check :
    typedOrbit9661.all (fun x => decide (negativeEnergy x=9 ∨ negativeEnergy x=27) &&
      typedLocalPairs.all (fun p => decide (deltaTuple x p.1 p.2≤1))) = true := by decide
theorem typed_orbit_9661_verified (x : Prefix×Sig) (hx : x∈typedOrbit9661) :
    (negativeEnergy x=9 ∨ negativeEnergy x=27) ∧ ∀ L∈planeSet, ∀ P∈L.powersetCard 2, deltaTuple x L P≤1 := by
  have hh : ∀ y∈typedOrbit9661, (negativeEnergy y=9 ∨ negativeEnergy y=27) ∧
     ∀ p∈typedLocalPairs,deltaTuple y p.1 p.2≤1 := by
    simpa [List.all_eq_true] using typed_orbit_9661_check
  obtain ⟨hE,hD⟩ := hh x hx
  refine ⟨hE,?_⟩
  intro L hL P hP
  exact hD (L,P) ((typed_local_pairs_iff L P).mpr ⟨hL,hP⟩)
#print axioms typed_orbit_9661_verified
end DotLean001
