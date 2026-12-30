import DotLean001.TypedSearch
open Finset
open scoped BigOperators
namespace DotLean001
variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]
theorem indexed_count_by_prefix (ps : Finset β) (cs : Finset α) (key : α→κ) (target : β→κ) :
    (indexedSearch ps cs key target).card =
      ∑ p∈ps, (lookupIndex (buildIndex cs key) (target p)).card := by
  unfold indexedSearch
  rw [card_biUnion]
  · apply sum_congr rfl
    intro p hp
    exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  · intro a ha b hb hab
    simp only [Function.onFun,disjoint_left]
    intro z hza hzb
    obtain ⟨x,hx,he⟩ := mem_image.mp hza
    obtain ⟨y,hy,hf⟩ := mem_image.mp hzb
    exact hab ((congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm)

theorem typed_count_by_prefix (a b c d : Nat) :
    (typedIndexed a b c d).card =
      ∑ p∈typedPrefixes a b c, (lookupIndex (buildIndex (typedChoices d) typedKey) (prefixTarget p)).card :=
  indexed_count_by_prefix _ _ _ _

#print axioms indexed_count_by_prefix
#print axioms typed_count_by_prefix
end DotLean001
