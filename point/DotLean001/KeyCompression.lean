import DotLean001.TypedSearch
open Finset
namespace DotLean001
-- Abstract keys can be encoded as natural numbers, provided injectivity on
-- the actual finite key domain is certified. A hash collision cannot silently
-- insert or omit any tuple.
variable {α β κ σ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ] [DecidableEq σ]
theorem encoded_search_eq (ps : Finset β) (cs : Finset α) (key : α→κ)
    (target : β→κ) (encode : κ→σ)
    (h : ∀ c∈cs, ∀ p∈ps, encode (key c)=encode (target p) → key c=target p) :
    indexedSearch ps cs (encode ∘ key) (encode ∘ target) =
      indexedSearch ps cs key target := by
  rw [indexedSearch_eq_direct,indexedSearch_eq_direct]
  ext z
  rcases z with ⟨p,c⟩
  constructor
  · intro hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    obtain ⟨hp,hc⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨hm,h c hc p hp he⟩
  · intro hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hm,congrArg encode he⟩
#print axioms encoded_search_eq
end DotLean001
