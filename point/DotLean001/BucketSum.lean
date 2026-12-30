import DotLean001.LookupFilter
open Finset
open scoped BigOperators
namespace DotLean001
variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

theorem index_partition (cs : Finset α) (keys : Finset β) (key : α→κ) (tag : β→κ)
    (hrange : ∀ x∈cs, ∃ p∈keys, key x=tag p) :
    cs = keys.biUnion (fun p => lookupIndex (buildIndex cs key) (tag p)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,he⟩ := hrange x hx
    exact mem_biUnion.mpr ⟨p,hp,(lookupIndex_iff cs key (tag p) x).mpr ⟨hx,he⟩⟩
  · intro hx
    obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hx
    exact ((lookupIndex_iff cs key (tag p) x).mp hm).1

theorem index_partition_disjoint (cs : Finset α) (keys : Finset β) (key : α→κ) (tag : β→κ)
    (hinj : Function.Injective tag) :
    (↑keys : Set β).PairwiseDisjoint (fun p => lookupIndex (buildIndex cs key) (tag p)) := by
  intro a ha b hb hab
  simp only [Function.onFun,disjoint_left]
  intro S hS hT
  have ha' := ((lookupIndex_iff cs key (tag a) S).mp hS).2
  have hb' := ((lookupIndex_iff cs key (tag b) S).mp hT).2
  exact hab (hinj (ha'.symm.trans hb'))

theorem constant_bucket_sum (cs : Finset α) (keys : Finset β) (key : α→κ) (tag : β→κ)
    (n : Nat) (f : α→Nat) (g : β→Nat)
    (hrange : ∀ x∈cs, ∃ p∈keys, key x=tag p)
    (hinj : Function.Injective tag)
    (hcard : ∀ p∈keys,(lookupIndex (buildIndex cs key) (tag p)).card=n)
    (hconst : ∀ p∈keys,∀ x∈lookupIndex (buildIndex cs key) (tag p),f x=g p) :
    ∑ x∈cs,f x = ∑ p∈keys,n*g p := by
  rw [index_partition cs keys key tag hrange,sum_biUnion (index_partition_disjoint cs keys key tag hinj)]
  apply sum_congr rfl
  intro p hp
  rw [sum_congr rfl (hconst p hp)]
  simp [hcard p hp,nsmul_eq_mul]

#print axioms index_partition
#print axioms constant_bucket_sum
end DotLean001
