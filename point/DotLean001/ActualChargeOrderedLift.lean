import DotLean001.ActualChargeMatrixRows
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

theorem pair_set_eq_of_ordered_mem (P : Finset Point) (hc : P.card=2)
    (q : Point×Point) (hq : q∈orderedPairs P) : ({q.1,q.2}:Finset Point)=P := by
  rcases q with ⟨x,y⟩
  obtain ⟨hx,hy,hne⟩ := (ordered_pair_mem P x y).mp hq
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  · simp [hc,hne]

theorem ordered_symmetric_sum (g : Finset Point→ℝ) :
    (∑ q∈orderedPairs (univ : Finset Point),g ({q.1,q.2}:Finset Point))=
      2*(∑ P∈pointPairSet,g P) := by
  classical
  rw [←point_pair_partition.1,sum_biUnion point_pair_partition.2]
  rw [mul_sum]
  apply sum_congr rfl
  intro P hP
  have hc : P.card=2 := (mem_powersetCard.mp hP).2
  rw [sum_congr rfl (fun q hq=>by rw [pair_set_eq_of_ordered_mem P hc q hq])]
  simp [ordered_pairs_card,hc,nsmul_eq_mul]

theorem actual_ordered_tight_outgoing (B : Family b) :
    (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
        (requiredPointOutgoing B ({p.1,p.2}:Finset Point):ℝ))=
      2*(∑ S∈tightPointPairs B,(requiredPointOutgoing B S:ℝ)) := by
  classical
  let g : Finset Point→ℝ := fun S=>if (through B S).card=13 then (requiredPointOutgoing B S:ℝ) else 0
  have hsum := ordered_symmetric_sum g
  have he (p : Point×Point) (hp : p∈orderedPairs (univ : Finset Point)) :
      (ordPointExcess B p=0) ↔ (through B ({p.1,p.2}:Finset Point)).card=13 := by
    rcases p with ⟨x,y⟩
    have hne : x≠y := ordered_pair_distinct_generic (univ : Finset Point) (x,y) hp
    unfold ordPointExcess
    simp only [Prod.fst,Prod.snd,if_neg hne]
    omega
  rw [sum_filter]
  have hL : (∑ p∈orderedPairs (univ : Finset Point),
      if ordPointExcess B p=0 then (requiredPointOutgoing B ({p.1,p.2}:Finset Point):ℝ) else 0)=
      ∑ p∈orderedPairs (univ : Finset Point),g ({p.1,p.2}:Finset Point) := by
    apply sum_congr rfl
    intro p hp
    simp only [g,he p hp]
  rw [hL,hsum]
  unfold g tightPointPairs
  rw [←sum_filter]

theorem actual_ordered_positive_incoming (B : Family b) :
    (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),
        actualOrderedPointCharge B p)=
      2*(∑ P∈positivePointPairs B,actualPointCharge B P) := by
  classical
  let g : Finset Point→ℝ := fun P=>if 13<(through B P).card then actualPointCharge B P else 0
  have hsum := ordered_symmetric_sum g
  have he (p : Point×Point) (hp : p∈orderedPairs (univ : Finset Point)) :
      (0<ordPointExcess B p) ↔ 13<(through B ({p.1,p.2}:Finset Point)).card := by
    rcases p with ⟨x,y⟩
    have hne : x≠y := ordered_pair_distinct_generic (univ : Finset Point) (x,y) hp
    unfold ordPointExcess
    simp only [Prod.fst,Prod.snd,if_neg hne]
    omega
  rw [sum_filter]
  have hL : (∑ p∈orderedPairs (univ : Finset Point),
      if 0<ordPointExcess B p then actualOrderedPointCharge B p else 0)=
      ∑ p∈orderedPairs (univ : Finset Point),g ({p.1,p.2}:Finset Point) := by
    apply sum_congr rfl
    intro p hp
    simp only [g,he p hp,actualOrderedPointCharge]
  rw [hL,hsum]
  unfold g positivePointPairs
  rw [←sum_filter]

theorem actual_ordered_point_conservation (B : Family 120) (h : IsCovering B) :
    (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
        (requiredPointOutgoing B ({p.1,p.2}:Finset Point):ℝ))=
    (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),
        actualOrderedPointCharge B p) := by
  rw [actual_ordered_tight_outgoing,actual_ordered_positive_incoming,
    actual_point_charge_conservation B h]

theorem actual_full_charge_allocation (B : Family 120) (h : IsCovering B)
    (hplane : ∀ S : Finset Point, ∀ hs : S.card=2,
      ∀ ht : (through B S).card=13, 0≤ orderedLinkDeviation B S →
      ∃ e : (↥(through B S)) ≃ PLabel,smallSignatureFamily B S e=planeSet) :
    (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ))≤
      (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),
        actualOrderedPointCharge B p)+
      ∑ q : Fin 120×Fin 120,(34+(orderedBlockDev B q:ℝ))*twiceTriR (orderedBlockDev B q) :=
  actual_charge_allocation_from_required B h hplane (actualOrderedPointCharge B)
    (le_of_eq (actual_ordered_point_conservation B h))

#print axioms actual_full_charge_allocation
end DotLean001
