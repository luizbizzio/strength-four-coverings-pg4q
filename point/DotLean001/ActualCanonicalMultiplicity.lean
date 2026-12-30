import DotLean001.ActualMatchingSeed
import DotLean001.ActualProfileTuple
import DotLean001.PlaneExtension
import DotLean001.PlaneFacts
import DotLean001.LocalClassificationSpec
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 1000
set_option linter.constructorNameAsVariable false

-- Abstract pair counting avoids evaluating a nested bounded universal
-- quantifier over the explicit canonical plane.
theorem canonical_distinct_line_intersection_of_nonempty (L K : Sig)
    (hL : L∈planeSet) (hK : K∈planeSet) (hne : L≠K)
    (hmeet : (L∩K).Nonempty) : (L∩K).card=1 := by
  classical
  have hlo : 0<(L∩K).card := card_pos.mpr hmeet
  by_contra! hnot
  have hgt : 1<(L∩K).card := by omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hgt
  let F := planeSet.filter (fun A=>i∈A ∧ j∈A)
  have hc : F.card=1 := plane_pair_unique i j hij
  have hsub : ({L,K}:Finset Sig)⊆F := by
    intro A hA
    simp only [mem_insert,mem_singleton] at hA
    rcases hA with rfl|rfl
    · exact mem_filter.mpr ⟨hL,(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩
    · exact mem_filter.mpr ⟨hK,(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩
  have hb := card_le_card hsub
  rw [hc] at hb
  simp [hne] at hb

-- Partition an arbitrary finite domain before specializing to Fin 120.
-- No proof search or evaluation unfolds the concrete point universe.
theorem degree_eq_or_excess_partition {α : Type*} [DecidableEq α]
    (T : Finset α) (d : α→Nat) (hd : ∀ z∈T,4≤d z) :
    T.filter (fun z=>d z=4) ∪ T.filter (fun z=>0<d z-4)=T ∧
      Disjoint (T.filter (fun z=>d z=4)) (T.filter (fun z=>0<d z-4)) := by
  constructor
  · ext z
    simp only [mem_union,mem_filter]
    constructor
    · rintro (hz|hz) <;> exact hz.1
    · intro hz
      have hb := hd z hz
      by_cases he : d z=4
      · exact Or.inl ⟨hz,he⟩
      · exact Or.inr ⟨hz,by omega⟩
  · rw [disjoint_left]
    intro z hzSmall hzPos
    have hh := (mem_filter.mp hzSmall).2
    have hp := (mem_filter.mp hzPos).2
    omega

theorem actual_occurrence_partition (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13) :
    actualSmallOccurrences B S ∪ positiveSignaturePoints B S=univ\S ∧
      Disjoint (actualSmallOccurrences B S) (positiveSignaturePoints B S) := by
  classical
  exact degree_eq_or_excess_partition (univ\S) (fun z=>(linkSignature B S z).card)
    (fun z hz=>(signature_card_bounds B h S hs ht z (mem_sdiff.mp hz).2).1)

theorem actual_labeled_incidence_sum (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2)
    (e : (↥(through B S)) ≃ PLabel) (L : Sig) :
    (∑ z∈univ\S,(L∩labeledSignature B S e z).card)=38*L.card := by
  have he (z : Point) : (L∩labeledSignature B S e z).card =
      ∑ v∈L,if v∈labeledSignature B S e z then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hf : L.filter (fun v => v∈labeledSignature B S e z)=L∩labeledSignature B S e z := by
      ext v
      simp
    rw [hf]
    simp
  simp_rw [he]
  rw [sum_comm]
  have hdeg (v : PLabel) :
      (∑ z∈univ\S,if v∈labeledSignature B S e z then (1:Nat) else 0)=38 := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact labeledSignature_degree B h S hs e v
  simp [hdeg,Nat.mul_comm]

theorem actual_labeled_line_excess_sum (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2)
    (e : (↥(through B S)) ≃ PLabel) (L : Sig) (hL : L.card=4) :
    (∑ z∈univ\S,typedExcess L (labeledSignature B S e z))=34 := by
  have hi := actual_labeled_incidence_sum B h S hs e L
  rw [hL] at hi
  have hi' : (∑ z∈univ\S,((L∩labeledSignature B S e z).card:ℤ))=152 := by
    exact_mod_cast hi
  have hc : (univ\S).card=118 := by simp [card_sdiff (subset_univ S),hs]
  unfold typedExcess
  rw [sum_sub_distrib,hi']
  simp [hc,nsmul_eq_mul]

theorem actual_canonical_multiplicity (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (L : Sig) (hL : L∈planeSet) :
    3*(occurrenceCount (actualSmallOccurrences B S) (labeledSignature B S e) L:ℤ)=
      34-∑ z∈positiveSignaturePoints B S,typedExcess L (labeledSignature B S e z) := by
  classical
  let M := actualSmallOccurrences B S
  let U := positiveSignaturePoints B S
  let sig := labeledSignature B S e
  have hsum := actual_labeled_line_excess_sum B h S hs e L (plane_lines_size L hL)
  obtain ⟨hunion,hdisj⟩ := actual_occurrence_partition B h S hs ht
  rw [←hunion,sum_union hdisj] at hsum
  change (∑ z∈M,typedExcess L (sig z))+(∑ z∈U,typedExcess L (sig z))=34 at hsum
  have hterm (z : Point) (hz : z∈M) :
      typedExcess L (sig z)=if sig z=L then (3:ℤ) else 0 := by
    have hZ : sig z∈planeSet := hcanon ▸ mem_image_of_mem sig hz
    by_cases he : sig z=L
    · rw [he]
      simp [typedExcess,plane_lines_size L hL]
    · have hLm : L∈smallSignatureFamily B S e := hcanon.symm ▸ hL
      obtain ⟨x,hx,hxL⟩ := mem_image.mp hLm
      have hmeet : (L∩sig z).Nonempty := by
        rw [←hxL]
        exact labeledSignature_meet B h S hs ht e x z
          (mem_sdiff.mp (mem_filter.mp hx).1).2
          (mem_sdiff.mp (mem_filter.mp hz).1).2
      have hi := canonical_distinct_line_intersection_of_nonempty L (sig z) hL hZ (Ne.symm he) hmeet
      simp [typedExcess,he,hi]
  have hsm : (∑ z∈M,typedExcess L (sig z))=
       3*(occurrenceCount M sig L:ℤ) := by
    rw [sum_congr rfl hterm,←sum_filter]
    simp [occurrenceCount,nsmul_eq_mul,mul_comm]
  rw [hsm] at hsum
  change 3*(occurrenceCount M sig L:ℤ)=34-∑ z∈U,typedExcess L (sig z)
  omega

theorem actual_occurrence_meets_canonical (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (z : Point) (hz : z∉S) :
    ∀ L∈planeSet,(L∩labeledSignature B S e z).Nonempty := by
  intro L hL
  have hLm : L∈smallSignatureFamily B S e := hcanon.symm ▸ hL
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hLm
  exact labeledSignature_meet B h S hs ht e x z (mem_sdiff.mp (mem_filter.mp hx).1).2 hz

theorem sum_actual_positive_permutation {R : Type*} [AddCommMonoid R]
    (B : Family b) (S : Finset Point) (l : List Point)
    (hl : l.Perm (positiveSignaturePoints B S).toList) (f : Point→R) :
    (∑ z∈positiveSignaturePoints B S,f z)=(l.map f).sum := by
  classical
  let U := positiveSignaturePoints B S
  have he : U.toList.toFinset=U := by simp
  calc
    _ = ∑ z∈U.toList.toFinset,f z := by rw [he]
    _ = (U.toList.map f).sum := List.sum_toFinset _ (Finset.nodup_toList U)
    _ = _ := (hl.map f).sum_eq.symm

def canonicalActualTuple (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (x y z w : Point) : Prefix×Sig :=
  (((labeledSignature B S e x,labeledSignature B S e y),labeledSignature B S e z),
    labeledSignature B S e w)

theorem actual_canonical_tuple_of_four_profile (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (a c d f : Nat) (hp : actualTightProfile B S=[a,c,d,f]) :
    ∃ x y z w : Point, [x,y,z,w].Perm (positiveSignaturePoints B S).toList ∧
      canonicalActualTuple B S e x y z w∈typedIndexed a c d f ∧
      ∀ L∈planeSet,lineMultiplicity (canonicalActualTuple B S e x y z w) L=
        occurrenceCount (actualSmallOccurrences B S) (labeledSignature B S e) L := by
  classical
  obtain ⟨x,y,z,w,hl,hvals⟩ := actual_four_occurrences B S a c d f hp
  let sig := labeledSignature B S e
  have hx (q : Point) (hq : q∈[x,y,z,w]) : q∈positiveSignaturePoints B S := by
    have hh := hl.mem_iff.mp hq
    simpa using hh
  have hnot (q : Point) (hq : q∈[x,y,z,w]) : q∉S :=
    (mem_sdiff.mp (mem_filter.mp (hx q hq)).1).2
  have hsize (q : Point) (hq : q∈[x,y,z,w]) (g : Nat)
      (hg : signatureExcess B S q=g) : (sig q).card=4+g := by
    have hb := (signature_card_bounds B h S hs ht q (hnot q hq)).1
    have he : (linkSignature B S q).card-4=g := hg
    rw [show (sig q).card=(linkSignature B S q).card from labeledSignature_card B S e q]
    omega
  simp at hvals
  have hA := hsize x (by simp) a hvals.1
  have hB := hsize y (by simp) c hvals.2.1
  have hC := hsize z (by simp) d hvals.2.2.1
  have hD := hsize w (by simp) f hvals.2.2.2
  have hm (L : Sig) (hL : L∈planeSet) :
      3*(occurrenceCount (actualSmallOccurrences B S) sig L:ℤ) =
      34-([sig x,sig y,sig z].map (typedExcess L)).sum-typedExcess L (sig w) := by
    have hmult := actual_canonical_multiplicity B h S hs ht e hcanon L hL
    have hsum := sum_actual_positive_permutation B S [x,y,z,w] hl
      (fun q => typedExcess L (sig q))
    rw [hsum] at hmult
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hmult ⊢
    change 3*(occurrenceCount (actualSmallOccurrences B S) sig L:ℤ)=_ at hmult
    omega
  have hi : canonicalActualTuple B S e x y z w∈typedIndexed a c d f := by
    apply realized_tuple_in_index a c d f (sig x) (sig y) (sig z) (sig w)
      (fun L => occurrenceCount (actualSmallOccurrences B S) sig L) hA hB hC hD
    · exact actual_occurrence_meets_canonical B h S hs ht e hcanon x (hnot x (by simp))
    · exact actual_occurrence_meets_canonical B h S hs ht e hcanon y (hnot y (by simp))
    · exact actual_occurrence_meets_canonical B h S hs ht e hcanon z (hnot z (by simp))
    · exact actual_occurrence_meets_canonical B h S hs ht e hcanon w (hnot w (by simp))
    · exact hm
  refine ⟨x,y,z,w,hl,hi,?_⟩
  intro L hL
  have him := indexed_line_multiplicity a c d f (sig x) (sig y) (sig z) (sig w) hi L hL
  have hmm := hm L hL
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at him hmm
  change lineMultiplicity (((sig x,sig y),sig z),sig w) L=
    (occurrenceCount (actualSmallOccurrences B S) sig L:ℤ)
  omega

#print axioms actual_canonical_multiplicity
#print axioms actual_canonical_tuple_of_four_profile
end DotLean001
