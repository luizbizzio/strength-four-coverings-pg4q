import DotLean001.WordAction
import DotLean001.NormalizedCounts
import DotLean001.DomainCounts
open Finset
namespace DotLean001
abbrev PrefixWitness := PairSig × List (Fin 9)
def wordPair (w : List (Fin 9)) (p : PairSig) : PairSig :=
  (wordSig w p.1,wordSig w p.2)
def choiceValid (g : Nat) (S : Sig) : Bool :=
  decide (S.card=4+g) && orderedPlane.all (fun L => decide ((L∩S).Nonempty))
theorem choice_valid_iff (g : Nat) (S : Sig) :
    choiceValid g S=true ↔ S∈typedChoices g := by
  rw [typedChoices_iff]
  simp [choiceValid,List.all_eq_true,planeSet]

def prefixWitnessValid (a b : Nat) (normal : Finset PairSig) (r : PrefixWitness) : Bool :=
  choiceValid a r.1.1 && choiceValid b r.1.2 && decide (wordPair r.2 r.1∈normal)

theorem prefix_valid_spec (a b : Nat) (normal : Finset PairSig) (r : PrefixWitness) :
  prefixWitnessValid a b normal r=true ↔
    r.1.1∈typedChoices a ∧ r.1.2∈typedChoices b ∧ wordPair r.2 r.1∈normal := by
  simp [prefixWitnessValid,Bool.and_eq_true,choice_valid_iff,and_assoc]

def targetPairs (rs : List PrefixWitness) : Finset PairSig := (rs.map Prod.fst).toFinset

theorem witness_target_subset (a b : Nat) (normal : Finset PairSig) (rs : List PrefixWitness)
    (h : rs.all (prefixWitnessValid a b normal)=true) :
    targetPairs rs⊆(typedChoices a).product (typedChoices b) := by
  intro p hp
  have hp' : p∈rs.map Prod.fst := by simpa [targetPairs] using hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp'
  have hg : ∀ r∈rs,prefixWitnessValid a b normal r=true := by simpa [List.all_eq_true] using h
  obtain ⟨ha,hb,_⟩ := (prefix_valid_spec a b normal r).mp (hg r hr)
  exact mem_product.mpr ⟨ha,hb⟩

theorem normalization_complete (a b : Nat) (normal : Finset PairSig) (rs : List PrefixWitness)
    (h : rs.all (prefixWitnessValid a b normal)=true)
    (hc : ((typedChoices a).product (typedChoices b)).card≤(targetPairs rs).card)
    (p : PairSig) (hp : p∈(typedChoices a).product (typedChoices b)) :
    ∃ w : List (Fin 9), wordPair w p∈normal := by
  have he : targetPairs rs=(typedChoices a).product (typedChoices b) :=
    eq_of_subset_of_card_le (witness_target_subset a b normal rs h) hc
  have hmem : p∈targetPairs rs := he.symm ▸ hp
  have hmp : p∈rs.map Prod.fst := by simpa [targetPairs] using hmem
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp hmp
  have hg : ∀ r∈rs,prefixWitnessValid a b normal r=true := by simpa [List.all_eq_true] using h
  have hr' := ((prefix_valid_spec a b normal r).mp (hg r hr)).2.2
  exact ⟨r.2,by simpa [heq] using hr'⟩

theorem normalize_tuple (a b c : Nat) (normal : Finset PairSig) (rs : List PrefixWitness)
    (h : rs.all (prefixWitnessValid a b normal)=true)
    (hc : ((typedChoices a).product (typedChoices b)).card≤(targetPairs rs).card)
    (x : Prefix×Sig) (hx : x∈typedIndexed a b c 1) :
    ∃ w : List (Fin 9), wordTuple w x∈restrictedIndex normal c 1 := by
  rcases x with ⟨⟨⟨A,B⟩,C⟩,D⟩
  obtain ⟨hA,hB,_,_,_⟩ := (typed_indexed_math_iff a b c 1 A B C D).mp hx
  obtain ⟨w,hw⟩ := normalization_complete a b normal rs h hc (A,B) (mem_product.mpr ⟨hA,hB⟩)
  refine ⟨w,?_⟩
  apply member_restricted a b c 1 normal _ (word_preserves_index w a b c 1 _ hx)
  rw [word_tuple_components]
  exact hw
#print axioms normalization_complete
#print axioms normalize_tuple
end DotLean001
