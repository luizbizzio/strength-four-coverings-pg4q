import DotLean001.GeneratorInvariance
open Finset
namespace DotLean001
def genSig (g : Fin 9) (S : Sig) : Sig := S.map (genEmbed g)
def genTuple (g : Fin 9) (x : Prefix×Sig) : Prefix×Sig :=
  (((genSig g x.1.1.1,genSig g x.1.1.2),genSig g x.1.2),genSig g x.2)
def wordSig (w : List (Fin 9)) (S : Sig) : Sig :=
  w.foldl (fun x g => genSig g x) S
def wordTuple (w : List (Fin 9)) (x : Prefix×Sig) : Prefix×Sig :=
  w.foldl (fun x g => genTuple g x) x

theorem gen_sig_eq (g : Fin 9) (S : Sig) : genSig g S=relabelSig (genEquiv g) S := by rfl
theorem gen_tuple_eq (g : Fin 9) (x : Prefix×Sig) : genTuple g x=relabelTuple (genEquiv g) x := by
  rcases x with ⟨⟨⟨A,B⟩,C⟩,D⟩
  simp [genTuple,relabelTuple,gen_sig_eq]

theorem word_tuple_components (w : List (Fin 9)) (x : Prefix×Sig) :
    wordTuple w x = (((wordSig w x.1.1.1,wordSig w x.1.1.2),wordSig w x.1.2),wordSig w x.2) := by
  induction w generalizing x with
  | nil => rcases x with ⟨⟨⟨A,B⟩,C⟩,D⟩; rfl
  | cons g w ih =>
    rcases x with ⟨⟨⟨A,B⟩,C⟩,D⟩
    simp only [wordTuple,wordSig,List.foldl_cons]
    change wordTuple w (genTuple g (((A,B),C),D)) = _
    rw [ih]
    rfl

theorem word_preserves_index (w : List (Fin 9)) (a b c d : Nat) (x : Prefix×Sig)
    (hx : x∈typedIndexed a b c d) : wordTuple w x∈typedIndexed a b c d := by
  induction w generalizing x with
  | nil => exact hx
  | cons g w ih =>
    change wordTuple w (genTuple g x)∈typedIndexed a b c d
    apply ih
    rw [gen_tuple_eq]
    exact generator_domain_preserved g a b c d x hx

theorem word_preserves_energy (w : List (Fin 9)) (x : Prefix×Sig) :
    negativeEnergy (wordTuple w x)=negativeEnergy x := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    change negativeEnergy (wordTuple w (genTuple g x))=negativeEnergy x
    rw [ih,gen_tuple_eq,generator_energy_preserved]

def goodDelta (x : Prefix×Sig) : Prop :=
  ∀ L∈planeSet, ∀ P∈L.powersetCard 2, deltaTuple x L P≤1

theorem relabel_goodDelta_iff (e : Fin 13 ≃ Fin 13) (he : planePreserving e)
    (x : Prefix×Sig) : goodDelta (relabelTuple e x) ↔ goodDelta x := by
  constructor
  · intro h L hL P hP
    have hL' : relabelSig e L∈planeSet := by
      rw [←he]
      exact mem_map.mpr ⟨L,hL,rfl⟩
    have hP' : relabelSig e P∈(relabelSig e L).powersetCard 2 := by
      rw [←relabel_powerset]
      exact mem_map.mpr ⟨P,hP,rfl⟩
    have hh := h _ hL' _ hP'
    rw [relabel_delta] at hh
    exact hh
  · exact relabel_max_delta e he x

theorem word_goodDelta_iff (w : List (Fin 9)) (x : Prefix×Sig) :
    goodDelta (wordTuple w x) ↔ goodDelta x := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    change goodDelta (wordTuple w (genTuple g x)) ↔ goodDelta x
    rw [ih,gen_tuple_eq,relabel_goodDelta_iff _ (gen_plane_preserving g)]

#print axioms word_preserves_index
#print axioms word_preserves_energy
#print axioms word_goodDelta_iff
end DotLean001
