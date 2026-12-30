import DotLean001.ActualCanonicalMultiplicity
import DotLean001.GlobalSignedCount
open Finset
open scoped BigOperators
namespace DotLean001

theorem canonical_line_for_label_pair (L K : Sig)
    (hL : L∈planeSet) (hK : K∈planeSet) (i j : PLabel)
    (hne : i≠j) (hiL : i∈L) (hjL : j∈L) (hiK : i∈K) (hjK : j∈K) :
    K=L := by
  by_contra he
  let F := planeSet.filter (fun A=>i∈A ∧ j∈A)
  have hc : F.card=1 := plane_pair_unique i j hne
  have hs : ({K,L}:Finset Sig)⊆F := by
    intro A hA
    simp only [mem_insert,mem_singleton] at hA
    rcases hA with rfl|rfl
    · exact mem_filter.mpr ⟨hK,hiK,hjK⟩
    · exact mem_filter.mpr ⟨hL,hiL,hjL⟩
  have hb := card_le_card hs
  simp [he,hc] at hb

theorem actual_small_pair_filter (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (L : Sig) (hL : L∈planeSet) (i j : PLabel) (hne : i≠j) (hiL : i∈L) (hjL : j∈L) :
    (actualSmallOccurrences B S).filter (fun z=>i∈labeledSignature B S e z ∧ j∈labeledSignature B S e z)=
      (actualSmallOccurrences B S).filter (fun z=>labeledSignature B S e z=L) := by
  ext z
  simp only [mem_filter]
  constructor
  · rintro ⟨hz,hi,hj⟩
    have hK : labeledSignature B S e z∈planeSet :=
      hcanon ▸ mem_image_of_mem (labeledSignature B S e) hz
    exact ⟨hz,canonical_line_for_label_pair L _ hL hK i j hne hiL hjL hi hj⟩
  · rintro ⟨hz,he⟩
    exact ⟨hz,he.symm ▸ hiL,he.symm ▸ hjL⟩

theorem actual_pair_block_count (B : Family b) (S : Finset Point)
    (hs : S.card=2) (e : (↥(through B S)) ≃ PLabel) (i j : PLabel) :
    ((B (e.symm i).val ∩ B (e.symm j).val).card : ℤ)=2+
      (((univ\S).filter (fun z=>i∈labeledSignature B S e z ∧ j∈labeledSignature B S e z)).card:ℤ) := by
  let u := (e.symm i).val
  let v := (e.symm j).val
  have hu : S⊆B u := (mem_filter.mp (e.symm i).property).2
  have hv : S⊆B v := (mem_filter.mp (e.symm j).property).2
  have hsub : S⊆B u∩B v := subset_inter hu hv
  have he : (univ\S).filter (fun z=>i∈labeledSignature B S e z ∧ j∈labeledSignature B S e z)=
       (B u∩B v)\S := by
    ext z
    simp only [mem_filter,mem_sdiff,mem_univ,true_and,mem_labeledSignature,
      linkSignature,through,insert_subset_iff,mem_inter]
    change (z∉S ∧ (z∈B u ∧ S⊆B u) ∧ (z∈B v ∧ S⊆B v)) ↔ (z∈B u ∧ z∈B v) ∧ z∉S
    tauto
  rw [he,card_sdiff hsub,hs]
  have hh := card_le_card hsub
  rw [hs] at hh
  change 2≤(B u∩B v).card at hh
  change ((B u∩B v).card:ℤ)=2+(((B u∩B v).card-2:Nat):ℤ)
  omega

theorem actual_pair_block_dev_from_occurrences (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (L : Sig) (hL : L∈planeSet) (i j : PLabel) (hne : i≠j) (hiL : i∈L) (hjL : j∈L) :
    orderedBlockDev B ((e.symm i).val,(e.symm j).val)=
      (occurrenceCount (actualSmallOccurrences B S) (labeledSignature B S e) L:ℤ)+
      (((positiveSignaturePoints B S).filter
        (fun z=>i∈labeledSignature B S e z ∧ j∈labeledSignature B S e z)).card:ℤ)-11 := by
  classical
  let M := actualSmallOccurrences B S
  let U := positiveSignaturePoints B S
  let P := fun z : Point=>i∈labeledSignature B S e z ∧ j∈labeledSignature B S e z
  obtain ⟨hunion,hdis⟩ := actual_occurrence_partition B h S hs ht
  have he : (univ\S).filter P = M.filter P∪U.filter P := by
    rw [←hunion]
    ext z
    simp only [mem_filter,mem_union]
    tauto
  have hdis' : Disjoint (M.filter P) (U.filter P) := by
    rw [disjoint_left] at hdis ⊢
    intro z hzM hzU
    exact hdis (mem_filter.mp hzM).1 (mem_filter.mp hzU).1
  have hcard := actual_pair_block_count B S hs e i j
  change ((B (e.symm i).val∩B (e.symm j).val).card:ℤ)=2+(((univ\S).filter P).card:ℤ) at hcard
  rw [he,card_union_of_disjoint hdis',Nat.cast_add] at hcard
  have hf : M.filter P = M.filter (fun z=>labeledSignature B S e z=L) :=
    actual_small_pair_filter B S e hcanon L hL i j hne hiL hjL
  rw [hf] at hcard
  have hne' : (e.symm i).val≠(e.symm j).val := by
    intro heq
    exact hne (e.symm.injective (Subtype.ext heq))
  simp only [orderedBlockDev,Prod.fst,Prod.snd,hne',if_false]
  change ((B (e.symm i).val∩B (e.symm j).val).card:ℤ)-13=_
  change _=((M.filter (fun z=>labeledSignature B S e z=L)).card:ℤ)+
    ((U.filter P).card:ℤ)-11
  omega

-- Relate a filtered occurrence count of a nodup finset list to its exact
-- finset count using the permutation of the actual positive occurrences.
theorem actual_positive_filter_count (B : Family b) (S : Finset Point)
    (l : List Point) (hl : l.Perm (positiveSignaturePoints B S).toList)
    (P : Point→Prop) [DecidablePred P] :
    ((positiveSignaturePoints B S).filter P).card=(l.filter (fun z=>decide (P z))).length := by
  let U := positiveSignaturePoints B S
  let f := fun z : Point => decide (P z)
  have hn : l.Nodup := hl.nodup_iff.mpr (Finset.nodup_toList U)
  have hnf : (l.filter f).Nodup := hn.filter f
  have hset : (l.filter f).toFinset=U.filter P := by
    ext z
    simp only [List.mem_toFinset,List.mem_filter,mem_filter]
    simp only [f,decide_eq_true_eq]
    have hh : z∈l ↔ z∈U := by rw [hl.mem_iff]; simp [U]
    rw [hh]
  rw [←hset,List.toFinset_card_of_nodup hnf]

theorem actual_positive_tuple_pair_count (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (x y z w : Point)
    (hl : [x,y,z,w].Perm (positiveSignaturePoints B S).toList) (i j : PLabel) :
    ((positiveSignaturePoints B S).filter
      (fun q=>i∈labeledSignature B S e q ∧ j∈labeledSignature B S e q)).card=
      ((rowTuple (canonicalActualTuple B S e x y z w)).filter
        (fun A=>decide (({i,j}:Sig)⊆A))).length := by
  classical
  let sig := labeledSignature B S e
  rw [actual_positive_filter_count B S [x,y,z,w] hl]
  have hP (A : Sig) : ({i,j}:Sig)⊆A ↔ i∈A ∧ j∈A := by
    simp [insert_subset_iff]
  change ([x,y,z,w].filter (fun q=>decide (i∈sig q ∧ j∈sig q))).length=
    ([sig x,sig y,sig z,sig w].filter (fun A=>decide (({i,j}:Sig)⊆A))).length
  simp_rw [hP]
  by_cases hx : i∈sig x ∧ j∈sig x <;>
    by_cases hy : i∈sig y ∧ j∈sig y <;>
    by_cases hz : i∈sig z ∧ j∈sig z <;>
    by_cases hw : i∈sig w ∧ j∈sig w <;>
    simp [hx,hy,hz,hw]

theorem typed_delta_matches_actual (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (x y z w : Point) (hl : [x,y,z,w].Perm (positiveSignaturePoints B S).toList)
    (hm : ∀ L∈planeSet,lineMultiplicity (canonicalActualTuple B S e x y z w) L=
        occurrenceCount (actualSmallOccurrences B S) (labeledSignature B S e) L)
    (L : Sig) (hL : L∈planeSet) (i j : PLabel) (hne : i≠j) (hiL : i∈L) (hjL : j∈L) :
    deltaTuple (canonicalActualTuple B S e x y z w) L ({i,j}:Sig)=
      orderedBlockDev B ((e.symm i).val,(e.symm j).val) := by
  have hd := actual_pair_block_dev_from_occurrences B h S hs ht e hcanon L hL i j hne hiL hjL
  rw [actual_positive_tuple_pair_count B S e x y z w hl i j] at hd
  unfold deltaTuple
  rw [hm L hL]
  exact hd.symm

#print axioms actual_pair_block_dev_from_occurrences
#print axioms typed_delta_matches_actual
end DotLean001
