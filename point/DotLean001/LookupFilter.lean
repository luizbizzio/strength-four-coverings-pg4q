import DotLean001.Indexed
open Finset
open scoped BigOperators
namespace DotLean001
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
theorem lookupIndex_eq_filter (cs : Finset α) (key : α→κ) (k : κ) :
    lookupIndex (buildIndex cs key) k = cs.filter (fun c => key c=k) := by
  ext c
  simp [lookupIndex_iff]
theorem index_empty_of_not_key (cs : Finset α) (key : α→κ) (k : κ)
    (h : k ∉ cs.image key) : lookupIndex (buildIndex cs key) k = ∅ := by
  rw [lookupIndex_eq_filter]
  apply eq_empty_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨hc,hk⟩ := mem_filter.mp ha
  exact h (mem_image.mpr ⟨a,hc,hk⟩)
#print axioms lookupIndex_eq_filter
#print axioms index_empty_of_not_key
end DotLean001
