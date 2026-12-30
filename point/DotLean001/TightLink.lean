import DotLean001.Excess
open Finset
open scoped BigOperators
namespace DotLean001
def linkSignature (B : Family b) (S : Finset Point) (z : Point) : Finset (Fin b) :=
 through B (insert z S)

theorem signature_subset (B : Family b) (S : Finset Point) (z : Point) :
 linkSignature B S z ⊆ through B S :=
 through_mono B (subset_insert z S)

theorem signature_card_bounds (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (z : Point) (hz : z∉S) :
    4≤(linkSignature B S z).card ∧ (linkSignature B S z).card≤13 := by
  constructor
  · exact triple_min B h _ (by rw [card_insert_of_not_mem hz,hs])
  · rw [←ht]
    exact card_le_card (signature_subset B S z)

theorem signatures_meet (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (x y : Point)
    (hx : x∉S) (hy : y∉S) (hxy : x≠y) :
    (linkSignature B S x ∩ linkSignature B S y).Nonempty := by
  have hxi : x∉insert y S := by simp [hxy,hx]
  have hc : (insert x (insert y S)).card=4 := by
    rw [card_insert_of_not_mem hxi,card_insert_of_not_mem hy,hs]
  obtain ⟨i,hi⟩ := h.2 _ hc
  refine ⟨i,mem_inter.mpr ⟨?_,?_⟩⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ i,?_⟩
    apply Subset.trans _ hi
    intro z hz
    simp only [mem_insert] at hz ⊢
    tauto
  · apply mem_filter.mpr
    exact ⟨mem_univ i,Subset.trans (subset_insert x _) hi⟩

theorem signature_degree (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (i : Fin b) (hi : i ∈ through B S) :
    ((univ \ S).filter (fun z => i∈linkSignature B S z)).card=38 := by
  have hsub : S⊆B i := (mem_filter.mp hi).2
  have he : (univ \ S).filter (fun z => i∈linkSignature B S z) = B i \ S := by
    ext z
    simp only [mem_filter,mem_sdiff,mem_univ,true_and,linkSignature,through,insert_subset_iff]
    tauto
  rw [he, card_sdiff hsub, h.1 i, hs]

theorem tight_link_excess (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (ht : (through B S).card=13) :
    (∑ z ∈ univ \ S, ((linkSignature B S z).card-4))=22 := by
  have he := triple_excess_sum B h S hs
  rw [ht] at he
  simpa [linkSignature] using he

#print axioms signature_card_bounds
#print axioms signatures_meet
#print axioms signature_degree
#print axioms tight_link_excess
end DotLean001
