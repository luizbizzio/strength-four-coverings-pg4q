import DotLean001.CodedCount
import DotLean001.CertifiedTree
open Finset
open scoped BigOperators
namespace DotLean001
def numericCountTree (as bs : Multiset Nat) (t : KeyTree) : Nat :=
  (as.map (fun ka => (bs.map (fun kb => ∑ p : Fin 13, 9*t.find (codedTarget ka kb p))).sum)).sum

theorem numeric_tree_eq (as bs cs : Multiset Nat) (t : KeyTree) (ht : t.ordered)
    (hc : (t.expand : Multiset Nat)=cs) :
    numericCountTree as bs t = numericCount as bs cs := by
  unfold numericCountTree numericCount
  simp_rw [KeyTree.find_multiset_exact t ht cs hc]
#print axioms numeric_tree_eq
end DotLean001
