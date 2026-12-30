import DotLean001.PlaneGenerators
import DotLean001.RelabelInvariance
open Finset
namespace DotLean001
theorem gen_plane_preserving (g : Fin 9) : planePreserving (genEquiv g) := by
  unfold planePreserving
  rw [Finset.map_eq_image]
  change planeSet.image (fun L => L.map (genEmbed g))=planeSet
  exact generators_preserve_plane g
theorem generator_domain_preserved (g : Fin 9) (a b c d : Nat) (x : Prefix×Sig)
    (hx : x∈typedIndexed a b c d) :
    relabelTuple (genEquiv g) x∈typedIndexed a b c d :=
  relabel_index (genEquiv g) (gen_plane_preserving g) a b c d x hx
theorem generator_energy_preserved (g : Fin 9) (x : Prefix×Sig) :
    negativeEnergy (relabelTuple (genEquiv g) x)=negativeEnergy x :=
  relabel_energy (genEquiv g) (gen_plane_preserving g) x

-- The maximum-deviation predicate is transported pointwise, with every
-- line and every pair in the image having a preimage.
theorem relabel_max_delta (e : Fin 13 ≃ Fin 13) (he : planePreserving e)
    (x : Prefix×Sig)
    (hx : ∀ L∈planeSet, ∀ P∈L.powersetCard 2, deltaTuple x L P≤1) :
    ∀ L∈planeSet, ∀ P∈L.powersetCard 2, deltaTuple (relabelTuple e x) L P≤1 := by
  intro L hL P hP
  have hL' : L∈planeSet.map (relabelEmbedding e) := by rw [he]; exact hL
  obtain ⟨K,hK,rfl⟩ := mem_map.mp hL'
  change P∈(relabelSig e K).powersetCard 2 at hP
  rw [←relabel_powerset] at hP
  obtain ⟨Q,hQ,rfl⟩ := mem_map.mp hP
  change deltaTuple (relabelTuple e x) (relabelSig e K) (relabelSig e Q)≤1
  rw [relabel_delta]
  exact hx K hK Q hQ
#print axioms generator_domain_preserved
#print axioms generator_energy_preserved
#print axioms relabel_max_delta
end DotLean001
