import DotLean001.TypedSearch
import DotLean001.PlaneFacts
open Finset
open scoped BigOperators
namespace DotLean001

def rowTuple (x : Prefix × Sig) : List Sig :=
  [x.1.1.1,x.1.1.2,x.1.2,x.2]
def lineMultiplicity (x : Prefix × Sig) (L : Sig) : Int :=
  (34-((rowTuple x).map (typedExcess L)).sum)/3
def deltaTuple (x : Prefix × Sig) (L P : Sig) : Int :=
  lineMultiplicity x L + ((rowTuple x).filter (fun S => decide (P⊆S))).length - 11
def negativeEnergy (x : Prefix × Sig) : Int :=
   ∑ L∈planeSet, ∑ P∈L.powersetCard 2,
     let d := deltaTuple x L P
     if d<0 then d*(d-1)/2 else 0

-- The three open classification statements are definitions, not assumed lemmas.
def Class9751 : Prop :=
  ∀ x∈typedIndexed 9 7 5 1, negativeEnergy x=8 ∧
    ∀ L∈planeSet, ∀ P∈L.powersetCard 2, deltaTuple x L P≤1
def Class9661 : Prop :=
  ∀ x∈typedIndexed 9 6 6 1, (negativeEnergy x=9 ∨ negativeEnergy x=27) ∧
    ∀ L∈planeSet, ∀ P∈L.powersetCard 2, deltaTuple x L P≤1
def Class8851 : Prop :=
  ∀ x∈typedIndexed 8 8 5 1, negativeEnergy x=9 ∧
    ∀ L∈planeSet, ∀ P∈L.powersetCard 2, deltaTuple x L P≤1

theorem indexed_line_multiplicity (a b c d : Nat) (A B C D : Sig)
    (hx : (((A,B),C),D)∈typedIndexed a b c d) (L : Sig) (hL : L∈planeSet) :
    3*lineMultiplicity (((A,B),C),D) L =
      34-([A,B,C,D].map (typedExcess L)).sum := by
  have he := (typed_indexed_math_iff a b c d A B C D).mp hx
  have h := he.2.2.2.2 L hL
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h ⊢
  unfold lineMultiplicity rowTuple
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  omega
#print axioms indexed_line_multiplicity
end DotLean001
