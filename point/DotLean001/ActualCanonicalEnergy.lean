import DotLean001.ActualCanonicalDelta
import DotLean001.ActualLineLabels
import DotLean001.LocalClassificationSpec
open Finset
open scoped BigOperators
namespace DotLean001
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def pairEmbedding (f : α↪β) : (α×α)↪(β×β) :=
  ⟨fun q=>(f q.1,f q.2), by
    intro p q hp
    exact Prod.ext (f.injective (congrArg Prod.fst hp)) (f.injective (congrArg Prod.snd hp))⟩

theorem orderedPairs_map_eq (Q : Finset α) (f : α↪β) :
    orderedPairs (Q.map f)=(orderedPairs Q).map (pairEmbedding f) := by
  ext q
  rcases q with ⟨x,y⟩
  constructor
  · intro hq
    obtain ⟨hx,hy,hne⟩ := (ordered_pair_mem (Q.map f) x y).mp hq
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨(i,j),(ordered_pair_mem Q i j).mpr ⟨hi,hj,fun he=>hne (congrArg f he)⟩,rfl⟩
  · intro hq
    obtain ⟨p,hp,he⟩ := mem_map.mp hq
    rcases p with ⟨i,j⟩
    obtain ⟨hi,hj,hne⟩ := (ordered_pair_mem Q i j).mp hp
    have hx : f i=x := congrArg Prod.fst he
    have hy : f j=y := congrArg Prod.snd he
    rw [←hx,←hy]
    exact (ordered_pair_mem (Q.map f) (f i) (f j)).mpr
      ⟨mem_map.mpr ⟨i,hi,rfl⟩,mem_map.mpr ⟨j,hj,rfl⟩,fun heq=>hne (f.injective heq)⟩

theorem pairs_partition_by_two_subsets (Q : Finset α) :
    ((Q.powersetCard 2).biUnion orderedPairs=orderedPairs Q) ∧
    (↑(Q.powersetCard 2) : Set (Finset α)).PairwiseDisjoint orderedPairs := by
  apply actual_line_pairs_partition Q (Q.powersetCard 2)
  · intro A hA
    exact (mem_powersetCard.mp hA).1
  · intro i hi j hj hne
    refine ⟨{i,j},mem_powersetCard.mpr ⟨?_,by simp [hne]⟩,by simp,by simp⟩
    simp [insert_subset_iff,hi,hj]
  · intro A hA C hC hne
    have ha := (mem_powersetCard.mp hA).2
    have hc := (mem_powersetCard.mp hC).2
    by_contra! hgt
    have eA : A∩C=A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have eC : A∩C=C := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (eA.symm.trans eC)

theorem triangular_product_even (d : ℤ) : d*(d-1)%2=0 := by
  by_cases he : d%2=0
  · simp [Int.mul_emod,he]
  · have hd : (d-1)%2=0 := by omega
    simp [Int.mul_emod,hd]

theorem twice_triangular_exact (d : ℤ) : 2*(d*(d-1)/2)=d*(d-1) := by
  have hh := triangular_product_even d
  omega

theorem actual_canonical_line_energy (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (x y z w : Point) (hl : [x,y,z,w].Perm (positiveSignaturePoints B S).toList)
    (hm : ∀ L∈planeSet,lineMultiplicity (canonicalActualTuple B S e x y z w) L=
        occurrenceCount (actualSmallOccurrences B S) (labeledSignature B S e) L)
    (L : Sig) (hL : L∈planeSet) :
    lineOrderedNegativeEnergy B (unlabelSignature B S e L)=
      4*(∑ P∈L.powersetCard 2,
        let d := deltaTuple (canonicalActualTuple B S e x y z w) L P
        if d<0 then d*(d-1)/2 else 0) := by
  classical
  let T := canonicalActualTuple B S e x y z w
  let d := deltaTuple T L
  let f := unlabelEmbedding B S e
  let D := fun q : PLabel×PLabel => orderedBlockDev B (f q.1,f q.2)
  let g := fun q : PLabel×PLabel => if D q<0 then D q*(D q-1) else 0
  have hmapped : orderedPairs (unlabelSignature B S e L)=(orderedPairs L).map (pairEmbedding f) :=
    orderedPairs_map_eq L f
  unfold lineOrderedNegativeEnergy
  rw [hmapped,sum_map]
  change (∑ q∈orderedPairs L,g q)=4*(∑ P∈L.powersetCard 2,if d P<0 then d P*(d P-1)/2 else 0)
  obtain ⟨hpart,hdis⟩ := pairs_partition_by_two_subsets L
  rw [←hpart,sum_biUnion hdis,mul_sum]
  apply sum_congr rfl
  intro P hP
  have hp := mem_powersetCard.mp hP
  have hterm : ∀ q∈orderedPairs P,g q=if d P<0 then d P*(d P-1) else 0 := by
    intro q hq
    rcases q with ⟨i,j⟩
    obtain ⟨hiP,hjP,hne⟩ := (ordered_pair_mem P i j).mp hq
    have he : ({i,j}:Sig)=P := by
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff,hiP,hjP]
      · simp [hne,hp.2]
    have hdelta := typed_delta_matches_actual B h S hs ht e hcanon x y z w hl hm L hL i j hne
       (hp.1 hiP) (hp.1 hjP)
    rw [he] at hdelta
    have hD : D (i,j)=d P := hdelta.symm
    unfold g
    rw [hD]
  rw [sum_congr rfl hterm]
  have hcard : (orderedPairs P).card=2 := by rw [ordered_pairs_card,hp.2]
  simp only [sum_const,nsmul_eq_mul,hcard,Nat.cast_ofNat]
  by_cases hd : d P<0
  · simp [hd]
    have hh := twice_triangular_exact (d P)
    omega
  · simp [hd]

theorem actual_canonical_link_energy (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (x y z w : Point) (hl : [x,y,z,w].Perm (positiveSignaturePoints B S).toList)
    (hm : ∀ L∈planeSet,lineMultiplicity (canonicalActualTuple B S e x y z w) L=
        occurrenceCount (actualSmallOccurrences B S) (labeledSignature B S e) L) :
    lineOrderedNegativeEnergy B (through B S)=
      4*negativeEnergy (canonicalActualTuple B S e x y z w) := by
  classical
  have hpart := actual_canonical_partition B S e
  rw [actual_link_negative_as_line_sum B S _ hpart.1 hpart.2]
  unfold actualCanonicalLines negativeEnergy
  rw [sum_image]
  · rw [mul_sum]
    apply sum_congr rfl
    intro L hL
    exact actual_canonical_line_energy B h S hs ht e hcanon x y z w hl hm L hL
  · intro L _ K _ he
    exact unlabel_injective B S e he

theorem typed_pair_bound_transfers (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet)
    (x y z w : Point) (hl : [x,y,z,w].Perm (positiveSignaturePoints B S).toList)
    (hm : ∀ L∈planeSet,lineMultiplicity (canonicalActualTuple B S e x y z w) L=
        occurrenceCount (actualSmallOccurrences B S) (labeledSignature B S e) L)
    (hbound : ∀ L∈planeSet,∀ P∈L.powersetCard 2,
      deltaTuple (canonicalActualTuple B S e x y z w) L P≤1)
    (u v : Fin b) (hu : u∈through B S) (hv : v∈through B S) (hne : u≠v) :
    orderedBlockDev B (u,v)≤1 := by
  let i := e ⟨u,hu⟩
  let j := e ⟨v,hv⟩
  have hij : i≠j := by
    intro he
    exact hne (congrArg Subtype.val (e.injective he))
  have hc := plane_pair_unique i j hij
  obtain ⟨L,hL⟩ := card_pos.mp (show 0<(planeSet.filter (fun L=>i∈L ∧ j∈L)).card by omega)
  obtain ⟨hLp,hiL,hjL⟩ := mem_filter.mp hL
  have hp : ({i,j}:Sig)∈L.powersetCard 2 := by
    exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hiL,hjL],by simp [hij]⟩
  have hd := hbound L hLp {i,j} hp
  rw [typed_delta_matches_actual B h S hs ht e hcanon x y z w hl hm L hLp i j hij hiL hjL] at hd
  simpa [i,j] using hd

#print axioms actual_canonical_link_energy
#print axioms typed_pair_bound_transfers
end DotLean001
