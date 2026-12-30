import DotLean001.LocalClassificationSpec
open Finset
open scoped BigOperators
namespace DotLean001

def relabelSig (e : Fin 13 ≃ Fin 13) (S : Sig) : Sig :=
  S.map e.toEmbedding

theorem relabel_mem (e : Fin 13 ≃ Fin 13) (S : Sig) (x : Fin 13) :
  e x∈relabelSig e S ↔ x∈S := by simp [relabelSig]

theorem relabel_inter (e : Fin 13 ≃ Fin 13) (A B : Sig) :
  relabelSig e A ∩ relabelSig e B = relabelSig e (A∩B) := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  simp [relabel_mem]

theorem relabel_subset (e : Fin 13 ≃ Fin 13) (A B : Sig) :
  relabelSig e A ⊆ relabelSig e B ↔ A⊆B := by
  constructor
  · intro h x hx
    exact (relabel_mem e B x).mp (h ((relabel_mem e A x).mpr hx))
  · intro h x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    exact (relabel_mem e B y).mpr (h ((relabel_mem e A y).mp hx))

theorem relabel_card (e : Fin 13 ≃ Fin 13) (S : Sig) :
  (relabelSig e S).card=S.card := by simp [relabelSig]

theorem relabel_excess (e : Fin 13 ≃ Fin 13) (L S : Sig) :
  typedExcess (relabelSig e L) (relabelSig e S) = typedExcess L S := by
  simp [typedExcess,relabel_inter,relabel_card]

def relabelTuple (e : Fin 13 ≃ Fin 13) (x : Prefix×Sig) : Prefix×Sig :=
  (((relabelSig e x.1.1.1,relabelSig e x.1.1.2),relabelSig e x.1.2),relabelSig e x.2)

theorem relabel_line_multiplicity (e : Fin 13 ≃ Fin 13) (x : Prefix×Sig) (L : Sig) :
  lineMultiplicity (relabelTuple e x) (relabelSig e L) = lineMultiplicity x L := by
  simp [lineMultiplicity,rowTuple,relabelTuple,relabel_excess]

theorem relabel_delta (e : Fin 13 ≃ Fin 13) (x : Prefix×Sig) (L P : Sig) :
    deltaTuple (relabelTuple e x) (relabelSig e L) (relabelSig e P) = deltaTuple x L P := by
  unfold deltaTuple
  rw [relabel_line_multiplicity]
  by_cases hA : P⊆x.1.1.1 <;> by_cases hB : P⊆x.1.1.2 <;>
    by_cases hC : P⊆x.1.2 <;> by_cases hD : P⊆x.2 <;>
    simp [rowTuple,relabelTuple,List.filter_cons,relabel_subset,hA,hB,hC,hD]

#print axioms relabel_delta
#print axioms relabel_line_multiplicity
end DotLean001
