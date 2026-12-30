import DotLean001.ActualLineCorePositive
open Finset
open scoped BigOperators
namespace DotLean001

def pointPairSet : Finset (Finset Point) :=
  (univ : Finset Point).powersetCard 2

def tightPointPairs (B : Family b) : Finset (Finset Point) :=
  pointPairSet.filter (fun P=>(through B P).card=13)

def positivePointPairs (B : Family b) : Finset (Finset Point) :=
  pointPairSet.filter (fun P=>13<(through B P).card)

theorem pointPairSet_card : pointPairSet.card=7140 := by
  unfold pointPairSet
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  decide

theorem ordered_point_pair_excess_sum (B : Family 120) (h : IsCovering B) :
    (∑ q∈orderedPairs (univ : Finset Point), ((through B ({q.1,q.2}:Finset Point)).card-13))=1560 := by
  have hset : orderedPairs (univ : Finset Point) =
      (univ : Finset Point).biUnion (fun x => (univ.erase x).image (fun y => (x,y))) := by
    ext q
    rcases q with ⟨x,y⟩
    simp [ordered_pair_mem,mem_biUnion,mem_erase] <;> tauto
  have hdisj : (↑(univ : Finset Point) : Set Point).PairwiseDisjoint
      (fun x => (univ.erase x).image (fun y => (x,y))) := by
    intro a ha b hb hab
    simp only [Function.onFun,disjoint_left]
    intro z hza hzb
    obtain ⟨x,hx,he⟩ := mem_image.mp hza
    obtain ⟨y,hy,hf⟩ := mem_image.mp hzb
    exact hab ((congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm)
  rw [hset,sum_biUnion hdisj]
  have ht (x : Point) :
      (∑ q∈(univ.erase x).image (fun y => (x,y)),((through B ({q.1,q.2}:Finset Point)).card-13))=
        ∑ y∈univ\({x}:Finset Point), ((through B (insert y {x})).card-13) := by
    rw [sum_image (fun a _ b _ hab => congrArg Prod.snd hab)]
    have he : (univ : Finset Point).erase x=univ\({x}:Finset Point) := by ext z; simp
    rw [he]
    apply sum_congr rfl
    intro y hy
    have hh : ({x,y}:Finset Point)=insert y {x} := by ext z; simp [or_comm]
    rw [hh]
  simp_rw [ht]
  exact total_ordered_pair_excess B h (by omega)

theorem point_pair_partition :
    pointPairSet.biUnion orderedPairs=orderedPairs (univ : Finset Point) ∧
    (↑pointPairSet : Set (Finset Point)).PairwiseDisjoint orderedPairs := by
  apply actual_line_pairs_partition
  · intro L hL
    exact subset_univ _
  · intro i hi j hj hij
    exact ⟨{i,j}, (by simp [pointPairSet,hij]),by simp,by simp⟩
  · intro L hL K hK hne
    have hLc : L.card=2 := (mem_powersetCard.mp hL).2
    have hKc : K.card=2 := (mem_powersetCard.mp hK).2
    by_contra! hh
    have hleft : L∩K=L := by
      apply eq_of_subset_of_card_le inter_subset_left
      omega
    have hright : L∩K=K := by
      apply eq_of_subset_of_card_le inter_subset_right
      omega
    exact hne (hleft.symm.trans hright)

theorem unordered_point_pair_excess_sum (B : Family 120) (h : IsCovering B) :
    (∑ P∈pointPairSet,((through B P).card-13))=780 := by
  have hs := ordered_point_pair_excess_sum B h
  rw [←point_pair_partition.1,sum_biUnion point_pair_partition.2] at hs
  have he (P : Finset Point) (hp : P∈pointPairSet) :
    (∑ q∈orderedPairs P,((through B ({q.1,q.2}:Finset Point)).card-13))=2*((through B P).card-13) := by
    have hc : P.card=2 := (mem_powersetCard.mp hp).2
    have hh (q : Point×Point) (hq : q∈orderedPairs P) : ({q.1,q.2}:Finset Point)=P := by
      rcases q with ⟨i,j⟩
      obtain ⟨hi,hj,hij⟩ := (ordered_pair_mem P i j).mp hq
      apply eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl <;> assumption
      · simp [hc,hij]
    rw [sum_congr rfl (fun q hq => by rw [hh q hq])]
    simp [ordered_pairs_card,hc,nsmul_eq_mul]
  rw [sum_congr rfl he,←mul_sum] at hs
  omega

theorem final_positive_count (B : Family 120) (h : IsCovering B)
    (hone : ∀ P∈positivePointPairs B,(through B P).card=14) :
    (positivePointPairs B).card=780 := by
  have hs := unordered_point_pair_excess_sum B h
  have he (P : Finset Point) (hp : P∈pointPairSet) :
      (through B P).card-13=if 13<(through B P).card then 1 else 0 := by
    have hcard : P.card=2 := (mem_powersetCard.mp hp).2
    have hmin := pair_min B h P hcard
    by_cases hh : 13<(through B P).card
    · have hm := hone P (mem_filter.mpr ⟨hp,hh⟩)
      simp [hh,hm]
    · simp [hh,show (through B P).card-13=0 by omega]
  rw [sum_congr rfl he,←sum_filter] at hs
  simpa [positivePointPairs] using hs

theorem final_tight_count (B : Family 120) (h : IsCovering B)
    (hone : ∀ P∈positivePointPairs B,(through B P).card=14) :
    (tightPointPairs B).card=6360 := by
  have hpos := final_positive_count B h hone
  have he : tightPointPairs B=pointPairSet\positivePointPairs B := by
    ext P
    simp only [tightPointPairs,positivePointPairs,mem_sdiff,mem_filter]
    constructor
    · rintro ⟨hp,ht⟩
      refine ⟨hp,?_⟩
      rintro ⟨_,hq⟩
      omega
    · rintro ⟨hp,hn⟩
      have hcard : P.card=2 := (mem_powersetCard.mp hp).2
      have hmin := pair_min B h P hcard
      have hle : ¬13<(through B P).card := fun hh=>hn ⟨hp,hh⟩
      exact ⟨hp,by omega⟩
  have hsub : positivePointPairs B ⊆ pointPairSet := by
    unfold positivePointPairs
    exact filter_subset _ _
  rw [he,card_sdiff hsub,pointPairSet_card,hpos]
#print axioms unordered_point_pair_excess_sum
#print axioms final_positive_count
#print axioms final_tight_count
end DotLean001
