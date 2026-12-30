import DotLean001.Indexed
set_option maxRecDepth 10000
set_option maxHeartbeats 0
open Finset
open scoped BigOperators
namespace DotLean001
abbrev Sig := Finset (Fin 13)
def orderedPlane : List Sig := [{1, 4, 7, 10}, {0, 4, 5, 6}, {3, 4, 9, 11}, {2, 4, 8, 12}, {0, 1, 2, 3}, {1, 6, 9, 12}, {1, 5, 8, 11}, {0, 10, 11, 12}, {3, 6, 8, 10}, {2, 5, 9, 10}, {0, 7, 8, 9}, {2, 6, 7, 11}, {3, 5, 7, 12}]
def planeSet : Finset Sig := orderedPlane.toFinset
def typedChoices (g : Nat) : Finset Sig :=
  ((univ : Finset (Fin 13)).powersetCard (4+g)).filter
    (fun S => orderedPlane.all (fun L => decide ((L∩S).Nonempty)) = true)
theorem typedChoices_iff (g : Nat) (S : Sig) :
    S ∈ typedChoices g ↔ S.card=4+g ∧ ∀ L∈planeSet, (L∩S).Nonempty := by
  simp [typedChoices,planeSet,List.all_eq_true]

def typedExcess (L S : Sig) : ℤ := ((L∩S).card : ℤ)-1
def typedKey (S : Sig) : List Int := orderedPlane.map (fun L => typedExcess L S % 3)
def typedTarget (pre : List Sig) : List Int :=
  orderedPlane.map (fun L => (34-(pre.map (typedExcess L)).sum)%3)
theorem typed_residue_exact (pre : List Sig) (S : Sig) :
    typedKey S = typedTarget pre ↔
      ∀ L∈planeSet, (34-(pre.map (typedExcess L)).sum-typedExcess L S)%3=0 := by
  unfold typedKey typedTarget
  rw [map_eq_iff_pointwise]
  simp only [planeSet,List.mem_toFinset]
  constructor
  · intro h L hl
    exact (mod_diff_zero_iff _ _).mpr (h L hl).symm
  · intro h L hl
    exact ((mod_diff_zero_iff _ _).mp (h L hl)).symm

abbrev Prefix := (Sig×Sig)×Sig
def typedPrefixes (a b c : Nat) : Finset Prefix :=
  ((typedChoices a).product (typedChoices b)).product (typedChoices c)
def prefixTarget (p : Prefix) : List Int := typedTarget [p.1.1,p.1.2,p.2]
def typedIndexed (a b c d : Nat) : Finset (Prefix × Sig) :=
  indexedSearch (typedPrefixes a b c) (typedChoices d) typedKey prefixTarget
theorem typed_indexed_math_iff (a b c d : Nat) (A B C D : Sig) :
    (((A,B),C),D)∈typedIndexed a b c d ↔
    A∈typedChoices a ∧ B∈typedChoices b ∧ C∈typedChoices c ∧ D∈typedChoices d ∧
      (∀ L∈planeSet, (34-([A,B,C].map (typedExcess L)).sum-typedExcess L D)%3=0) := by
  unfold typedIndexed
  rw [indexedSearch_eq_direct]
  simp [directSearch,typedPrefixes,prefixTarget,typed_residue_exact,and_assoc]

-- Concrete canonical plane's 13 blocks and unique line through any pair.
#print axioms typedChoices_iff
#print axioms typed_indexed_math_iff
end DotLean001
