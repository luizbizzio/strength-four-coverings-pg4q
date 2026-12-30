import DotLean001.RelabelLocal
open Finset
open scoped BigOperators
namespace DotLean001
theorem relabel_inj (e : Fin 13 ≃ Fin 13) : Function.Injective (relabelSig e) := by
  intro A B h
  ext x
  rw [←relabel_mem e A x,←relabel_mem e B x,h]
def relabelEmbedding (e : Fin 13 ≃ Fin 13) : Sig ↪ Sig := ⟨relabelSig e,relabel_inj e⟩
theorem relabel_inverse (e : Fin 13 ≃ Fin 13) (S : Sig) :
  relabelSig e (relabelSig e.symm S)=S := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [relabel_mem]
  simpa only [e.symm_apply_apply] using (relabel_mem e.symm S (e y))

theorem relabel_powerset (e : Fin 13 ≃ Fin 13) (L : Sig) (k : Nat) :
  (L.powersetCard k).map (relabelEmbedding e) =
    (relabelSig e L).powersetCard k := by
  ext P
  constructor
  · intro hp
    obtain ⟨Q,hQ,rfl⟩ := mem_map.mp hp
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hQ
    exact mem_powersetCard.mpr ⟨(relabel_subset e Q L).mpr hsub,by simpa [relabelEmbedding,relabel_card] using hc⟩
  · intro hp
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hp
    let Q := relabelSig e.symm P
    have hQ : relabelSig e Q=P := relabel_inverse e P
    have hqsub : Q⊆L := (relabel_subset e Q L).mp (by rw [hQ]; exact hsub)
    have hqc : Q.card=k := by rw [←relabel_card e Q,hQ,hc]
    exact mem_map.mpr ⟨Q,mem_powersetCard.mpr ⟨hqsub,hqc⟩,hQ⟩

def planePreserving (e : Fin 13 ≃ Fin 13) : Prop :=
  planeSet.map (relabelEmbedding e)=planeSet

theorem relabel_choice (e : Fin 13 ≃ Fin 13) (he : planePreserving e)
    (g : Nat) (S : Sig) (hS : S∈typedChoices g) :
    relabelSig e S∈typedChoices g := by
  obtain ⟨hc,hm⟩ := (typedChoices_iff g S).mp hS
  apply (typedChoices_iff g _).mpr
  refine ⟨by rw [relabel_card,hc],?_⟩
  intro L hL
  have hL' : L∈planeSet.map (relabelEmbedding e) := by rw [he]; exact hL
  obtain ⟨K,hK,rfl⟩ := mem_map.mp hL'
  change (relabelSig e K ∩ relabelSig e S).Nonempty
  rw [relabel_inter]
  obtain ⟨x,hx⟩ := hm K hK
  exact ⟨e x,(relabel_mem e _ x).mpr hx⟩

theorem relabel_index (e : Fin 13 ≃ Fin 13) (he : planePreserving e)
    (a b c d : Nat) (x : Prefix×Sig) (hx : x∈typedIndexed a b c d) :
    relabelTuple e x∈typedIndexed a b c d := by
  rcases x with ⟨⟨⟨A,B⟩,C⟩,D⟩
  obtain ⟨hA,hB,hC,hD,hres⟩ := (typed_indexed_math_iff a b c d A B C D).mp hx
  apply (typed_indexed_math_iff a b c d _ _ _ _).mpr
  refine ⟨relabel_choice e he a A hA,relabel_choice e he b B hB,
    relabel_choice e he c C hC,relabel_choice e he d D hD,?_⟩
  intro L hL
  have hL' : L∈planeSet.map (relabelEmbedding e) := by rw [he]; exact hL
  obtain ⟨K,hK,rfl⟩ := mem_map.mp hL'
  have hr := hres K hK
  simpa [relabelTuple,relabelEmbedding,relabel_excess] using hr

theorem relabel_energy (e : Fin 13 ≃ Fin 13) (he : planePreserving e)
    (x : Prefix×Sig) : negativeEnergy (relabelTuple e x)=negativeEnergy x := by
  unfold negativeEnergy
  have hplane : planeSet.map (relabelEmbedding e)=planeSet := he
  conv_lhs => rw [←hplane,Finset.sum_map]
  apply sum_congr rfl
  intro L hL
  change (∑ P∈(relabelSig e L).powersetCard 2,
      let d := deltaTuple (relabelTuple e x) (relabelSig e L) P
      if d<0 then d*(d-1)/2 else 0) = _
  rw [←relabel_powerset,Finset.sum_map]
  apply sum_congr rfl
  intro P hP
  change (let d := deltaTuple (relabelTuple e x) (relabelSig e L) (relabelSig e P);
      if d<0 then d*(d-1)/2 else 0) = (let d := deltaTuple x L P; if d<0 then d*(d-1)/2 else 0)
  rw [relabel_delta]

#print axioms relabel_index
#print axioms relabel_energy
end DotLean001
