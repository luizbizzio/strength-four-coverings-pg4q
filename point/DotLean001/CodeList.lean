import DotLean001.TernaryEncoding
import DotLean001.LookupFilter
open Finset
namespace DotLean001
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.constructorNameAsVariable false
attribute [local irreducible] typedChoices

def codeList (g : Nat) : Multiset Nat :=
    (typedChoices g).val.map (ternaryCode ∘ typedKey)

theorem count_card_filter (s : Multiset Nat) (k : Nat) :
    s.count k = (s.filter (fun x => x=k)).card := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    by_cases h : a=k
    · subst a
      simp [ih]
    · simp [h,Ne.symm h,ih]

theorem count_map_eq_filter_card {α : Type*} [DecidableEq α] (s : Finset α) (f : α→Nat) (k : Nat) :
    (s.val.map f).count k = (s.filter (fun x => f x=k)).card := by
  rw [count_card_filter,Multiset.filter_map,Multiset.card_map]
  rfl

theorem code_lookup_count (g : Nat) (k : List Int)
    (hklen : k.length=orderedPlane.length)
    (hkdigit : ∀ a∈k, 0≤a ∧ a<3) :
    (lookupIndex (buildIndex (typedChoices g) typedKey) k).card =
      (codeList g).count (ternaryCode k) := by
  rw [lookupIndex_eq_filter]
  have hfilter : (typedChoices g).filter (fun S => typedKey S=k) =
      (typedChoices g).filter (fun S => ternaryCode (typedKey S)=ternaryCode k) := by
    ext S
    simp only [mem_filter]
    constructor
    · rintro ⟨hs,h⟩
      exact ⟨hs,congrArg ternaryCode h⟩
    · rintro ⟨hs,h⟩
      exact ⟨hs,ternaryCode_inj _ _ (by rw [typedKey_length,hklen]) (typedKey_digits S) hkdigit h⟩
  rw [hfilter]
  unfold codeList
  exact (count_map_eq_filter_card (typedChoices g) (ternaryCode ∘ typedKey) (ternaryCode k)).symm

#print axioms code_lookup_count
end DotLean001
