import DotLean001.PrefixEncoding
import DotLean001.PrefixNormalization
import DotLean001.TupleEncoding
import DotLean001.TypedOrbit9751
import DotLean001.TypedOrbit9661
import DotLean001.TypedOrbit8851
open Finset
namespace DotLean001

-- An executable test equivalent to membership in the mathematical indexed domain.
def tupleValid (a b c d : Nat) (x : Prefix×Sig) : Bool :=
  choiceValid a x.1.1.1 && choiceValid b x.1.1.2 &&
  choiceValid c x.1.2 && choiceValid d x.2 &&
  orderedPlane.all (fun L => decide ((34-((rowTuple x).map (typedExcess L)).sum)%3=0))

theorem tuple_valid_iff (a b c d : Nat) (x : Prefix×Sig) :
    tupleValid a b c d x=true ↔ x∈typedIndexed a b c d := by
  rcases x with ⟨⟨⟨A,B⟩,C⟩,D⟩
  rw [typed_indexed_math_iff]
  simp only [tupleValid,rowTuple,Bool.and_eq_true,choice_valid_iff,List.all_eq_true,
    decide_eq_true_eq,planeSet,List.mem_toFinset,and_assoc]
  constructor <;> rintro ⟨hA,hB,hC,hD,h⟩ <;> refine ⟨hA,hB,hC,hD,?_⟩
  · intro L hL
    have hh := h L hL
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hh ⊢
    have he : 34-(typedExcess L A+(typedExcess L B+(typedExcess L C+typedExcess L D))) =
       34-(typedExcess L A+(typedExcess L B+typedExcess L C))-typedExcess L D := by ring
    rw [←he]
    exact hh
  · intro L hL
    have hh := h L hL
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hh ⊢
    have he : 34-(typedExcess L A+(typedExcess L B+(typedExcess L C+typedExcess L D))) =
       34-(typedExcess L A+(typedExcess L B+typedExcess L C))-typedExcess L D := by ring
    rw [he]
    exact hh

structure ReducedWitness where
  root : Prefix×Sig
  word : List (Fin 9)
  image : Prefix×Sig
deriving DecidableEq

def reducedWitnessValid (roots : List (Prefix×Sig)) (normal : Finset PairSig) (r : ReducedWitness) : Bool :=
  decide (r.root∈roots) && decide (wordTuple r.word r.root=r.image) && decide (r.image.1.1∈normal)

theorem reduced_witness_valid_iff (roots : List (Prefix×Sig)) (normal : Finset PairSig) (r : ReducedWitness) :
  reducedWitnessValid roots normal r=true ↔ r.root∈roots ∧ wordTuple r.word r.root=r.image ∧ r.image.1.1∈normal := by
  simp [reducedWitnessValid,Bool.and_eq_true,and_assoc]

def reducedImages (rs : List ReducedWitness) : Finset (Prefix×Sig) :=
  (rs.map ReducedWitness.image).toFinset

theorem reduced_images_card (rs : List ReducedWitness)
    (h : ((rs.map ReducedWitness.image).map tupleCode).Nodup) : (reducedImages rs).card=rs.length := by
  unfold reducedImages
  rw [List.toFinset_card_of_nodup (nodup_of_mapped _ _ h),List.length_map]

def goodLocal (P : Int→Prop) (x : Prefix×Sig) : Prop := P (negativeEnergy x) ∧ goodDelta x

theorem word_good_local_iff (P : Int→Prop) (w : List (Fin 9)) (x : Prefix×Sig) :
   goodLocal P (wordTuple w x) ↔ goodLocal P x := by
  unfold goodLocal
  rw [word_preserves_energy,word_goodDelta_iff]

theorem reduced_complete (a b c : Nat) (normal : Finset PairSig) (roots : List (Prefix×Sig)) (rs : List ReducedWitness)
    (hroots : ∀ r∈roots,r∈typedIndexed a b c 1)
    (hvalid : rs.all (reducedWitnessValid roots normal)=true)
    (hcard : (restrictedIndex normal c 1).card≤(reducedImages rs).card) :
    reducedImages rs=restrictedIndex normal c 1 := by
  apply eq_of_subset_of_card_le _ hcard
  intro x hx
  have hxm : x∈rs.map ReducedWitness.image := by simpa [reducedImages] using hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxm
  have hv : ∀ r∈rs,reducedWitnessValid roots normal r=true := by simpa [List.all_eq_true] using hvalid
  obtain ⟨hroot,he,hp⟩ := (reduced_witness_valid_iff roots normal r).mp (hv r hr)
  have hm := word_preserves_index r.word a b c 1 r.root (hroots r.root hroot)
  rw [he] at hm
  exact member_restricted a b c 1 normal r.image hm hp

theorem reduced_good (a b c : Nat) (P : Int→Prop) (normal : Finset PairSig) (roots : List (Prefix×Sig)) (rs : List ReducedWitness)
    (hroots : ∀ r∈roots,r∈typedIndexed a b c 1)
    (hgood : ∀ r∈roots,goodLocal P r)
    (hvalid : rs.all (reducedWitnessValid roots normal)=true)
    (hcard : (restrictedIndex normal c 1).card≤(reducedImages rs).card)
    (x : Prefix×Sig) (hx : x∈restrictedIndex normal c 1) : goodLocal P x := by
  have he := reduced_complete a b c normal roots rs hroots hvalid hcard
  rw [←he] at hx
  have hxm : x∈rs.map ReducedWitness.image := by simpa [reducedImages] using hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxm
  have hv : ∀ r∈rs,reducedWitnessValid roots normal r=true := by simpa [List.all_eq_true] using hvalid
  obtain ⟨hroot,he,_⟩ := (reduced_witness_valid_iff roots normal r).mp (hv r hr)
  rw [←he,word_good_local_iff]
  exact hgood r.root hroot

#print axioms tuple_valid_iff
#print axioms reduced_complete
#print axioms reduced_good
end DotLean001
