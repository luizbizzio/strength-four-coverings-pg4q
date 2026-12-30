import DotLean001.TightLink
import DotLean001.Fractional
open Finset
open scoped BigOperators
namespace DotLean001

-- An arbitrary enumeration of the actual through-block indices, not a
-- geometric identification. Geometry will be deduced only after rigidity.
noncomputable def actualLabelEquiv (B : Family b) (S : Finset Point)
    (ht : (through B S).card=13) : (↥(through B S)) ≃ PLabel :=
  Fintype.equivFinOfCardEq (by simpa using ht)

def labeledSignature (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (z : Point) : Finset PLabel :=
  ((through B S).attach.filter (fun i => i.val ∈ linkSignature B S z)).map e.toEmbedding

theorem mem_labeledSignature (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (z : Point) (v : PLabel) :
    v ∈ labeledSignature B S e z ↔ (e.symm v).val ∈ linkSignature B S z := by
  classical
  unfold labeledSignature
  constructor
  · intro hv
    obtain ⟨i,hi,he⟩ := mem_map.mp hv
    have he' : e i=v := he
    have he'' : e.symm v=i := by rw [←he',e.symm_apply_apply]
    rw [he'']
    exact (mem_filter.mp hi).2
  · intro hv
    exact mem_map.mpr ⟨e.symm v,mem_filter.mpr ⟨mem_attach _ _,hv⟩,e.apply_symm_apply v⟩

theorem labeledSignature_card (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (z : Point) :
    (labeledSignature B S e z).card=(linkSignature B S z).card := by
  classical
  let U := (through B S).attach.filter (fun i => i.val ∈ linkSignature B S z)
  let emb : (↥(through B S)) ↪ Fin b := ⟨Subtype.val,Subtype.val_injective⟩
  have he : U.map emb=linkSignature B S z := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,hji⟩ := mem_map.mp hi
      change j.val=i at hji
      rw [←hji]
      exact (mem_filter.mp hj).2
    · intro hi
      let j : ↥(through B S) := ⟨i,signature_subset B S z hi⟩
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_attach _ _,hi⟩,rfl⟩
  calc
    (labeledSignature B S e z).card = U.card := by simp [labeledSignature,U]
    _ = (U.map emb).card := by rw [card_map]
    _ = (linkSignature B S z).card := congrArg Finset.card he

theorem labeledSignature_degree (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2)
    (e : (↥(through B S)) ≃ PLabel) (v : PLabel) :
    ((univ\S).filter (fun z => v∈labeledSignature B S e z)).card=38 := by
  have he : (univ\S).filter (fun z => v∈labeledSignature B S e z)=
      (univ\S).filter (fun z => (e.symm v).val∈linkSignature B S z) := by
    ext z
    simp only [mem_filter,mem_labeledSignature]
  rw [he]
  exact signature_degree B h S hs _ (e.symm v).property

theorem labeledSignature_meet (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (x y : Point) (hx : x∉S) (hy : y∉S) :
    (labeledSignature B S e x ∩ labeledSignature B S e y).Nonempty := by
  classical
  by_cases he : x=y
  · subst y
    rw [inter_self]
    apply card_pos.mp
    rw [labeledSignature_card]
    have hh := (signature_card_bounds B h S hs ht x hx).1
    omega
  · obtain ⟨i,hi⟩ := signatures_meet B h S hs x y hx hy he
    let j : ↥(through B S) := ⟨i,signature_subset B S x (mem_inter.mp hi).1⟩
    refine ⟨e j,mem_inter.mpr ⟨?_,?_⟩⟩
    · rw [mem_labeledSignature,e.symm_apply_apply]
      exact (mem_inter.mp hi).1
    · rw [mem_labeledSignature,e.symm_apply_apply]
      exact (mem_inter.mp hi).2

#print axioms labeledSignature_card
#print axioms labeledSignature_degree
#print axioms labeledSignature_meet
end DotLean001
