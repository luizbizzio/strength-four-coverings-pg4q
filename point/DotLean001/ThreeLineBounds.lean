import DotLean001.TypedSearch
open Finset
namespace DotLean001
def threeLines (S : Sig) : Finset Sig :=
  planeSet.filter (fun L => (L∩S).card=3)
def badThree (g h : Nat) : Finset Sig :=
  (typedChoices g).filter (fun S => (threeLines S).card<h)
theorem three_line_bound_from_empty (g h : Nat) (h0 : (badThree g h).card=0) (S : Sig) (hS : S∈typedChoices g) :
    h≤(threeLines S).card := by
  by_contra hn
  have hm : S∈badThree g h := mem_filter.mpr ⟨hS,lt_of_not_ge hn⟩
  rw [card_eq_zero.mp h0] at hm
  exact not_mem_empty _ hm
end DotLean001
