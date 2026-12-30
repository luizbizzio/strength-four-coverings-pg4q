import DotLean001.ActualSpecialProfiles
import DotLean001.ActualLineCanonicalProfile
import DotLean001.GlobalActual
import DotLean001.Scalar
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

def negativeBlockWeight (B : Family b) (q : Fin b×Fin b) : ℤ :=
  if orderedBlockDev B q<0 then orderedBlockDev B q*(orderedBlockDev B q-1) else 0

def positiveBlockWeight (B : Family b) (q : Fin b×Fin b) : ℤ :=
  if 2≤orderedBlockDev B q then orderedBlockDev B q*(orderedBlockDev B q-1) else 0

theorem negative_block_weight_nonneg (B : Family b) (q : Fin b×Fin b) :
    0≤negativeBlockWeight B q := by
  unfold negativeBlockWeight
  split
  · exact triangular_scaled_nonnegative _
  · omega

theorem positive_block_weight_nonneg (B : Family b) (q : Fin b×Fin b) :
    0≤positiveBlockWeight B q := by
  unfold positiveBlockWeight
  split
  · exact triangular_scaled_nonnegative _
  · omega

theorem negative_block_weight_diagonal (B : Family b) (i : Fin b) :
    negativeBlockWeight B (i,i)=0 := by simp [negativeBlockWeight,orderedBlockDev]

-- A row version of weighted_ordered_intersection for any diagonal-zero
-- signed edge weight, not just the raw block deviation.
theorem actual_weighted_link_zero_diagonal (B : Family b) (x y : Point)
    (w : Fin b×Fin b→ℤ) (hdiag : ∀ i,w (i,i)=0) :
    (∑ q : Fin b×Fin b,
      if x∈B q.1∩B q.2 ∧ y∈B q.1∩B q.2 then w q else 0)=
      ∑ q∈orderedPairs (through B ({x,y}:Finset Point)),w q := by
  classical
  let S : Finset Point := {x,y}
  have ht (q : Fin b×Fin b) :
      (if x∈B q.1∩B q.2 ∧ y∈B q.1∩B q.2 then w q else 0)=
        if q∈orderedPairs (through B S) then w q else 0 := by
    rcases q with ⟨i,j⟩
    by_cases he : i=j
    · subst j
      simp [hdiag,ordered_pair_mem]
    · have heq : x∈B i∩B j ∧ y∈B i∩B j ↔ (i,j)∈orderedPairs (through B S) := by
        simp only [ordered_pair_mem,mem_filter,mem_univ,true_and,through,S,
          insert_subset_iff,singleton_subset_iff,mem_inter]
        tauto
      simp only [Prod.fst,Prod.snd,heq]
  simp_rw [ht,←sum_filter]
  have hf : (univ.filter (fun q : Fin b×Fin b=>q∈orderedPairs (through B S)))=
      orderedPairs (through B S) := by ext q; simp
  rw [hf]

theorem actual_negative_double_count (B : Family b) :
    (∑ p∈orderedPairs (univ : Finset Point),
      lineOrderedNegativeEnergy B (through B ({p.1,p.2}:Finset Point)))=
      ∑ q : Fin b×Fin b,
        ((B q.1∩B q.2).card:ℤ)*(((B q.1∩B q.2).card:ℤ)-1)*negativeBlockWeight B q := by
  have he := weighted_ordered_intersection B (negativeBlockWeight B)
  simp_rw [actual_weighted_link_zero_diagonal B _ _ (negativeBlockWeight B)
    (negative_block_weight_diagonal B)] at he
  exact he

theorem negative_edge_cost_scaled (B : Family b) (q : Fin b×Fin b) :
    ((B q.1∩B q.2).card:ℤ)*(((B q.1∩B q.2).card:ℤ)-1)*negativeBlockWeight B q ≤
      4*((34+orderedBlockDev B q)*negativeBlockWeight B q) := by
  rcases q with ⟨i,j⟩
  let d := orderedBlockDev B (i,j)
  let s : ℤ := (B i∩B j).card
  change s*(s-1)*negativeBlockWeight B (i,j)≤4*((34+d)*negativeBlockWeight B (i,j))
  by_cases hd : d<0
  · have hne : i≠j := by
      intro he
      subst j
      simp [d,orderedBlockDev] at hd
    have he : d=s-13 := by simp [d,s,orderedBlockDev,hne]
    have hs0 : 0≤s := by dsimp [s]; positivity
    have hs12 : s≤12 := by omega
    have hcap := negative_edge_capacity s hs0 hs12
    have hn := negative_block_weight_nonneg B (i,j)
    have hb := mul_le_mul_of_nonneg_right hcap hn
    calc
      _ ≤ (4*(21+s))*negativeBlockWeight B (i,j) := hb
      _ = _ := by rw [he]; ring
  · have hz : negativeBlockWeight B (i,j)=0 := by simp [negativeBlockWeight,show ¬orderedBlockDev B (i,j)<0 from hd]
    simp [hz]

-- All quantities here use ordered point pairs and ordered block edges;
-- each ordinary contribution is scaled twice, negative energies four times.
-- A local allowance is admissible precisely when 4*allowance≤negative energy.
theorem global_negative_allocation_bound (B : Family b) (allowance : (Point×Point)→ℤ)
    (hbound : ∀ p∈orderedPairs (univ : Finset Point),
      4*allowance p≤lineOrderedNegativeEnergy B (through B ({p.1,p.2}:Finset Point))) :
    (∑ p∈orderedPairs (univ : Finset Point),allowance p)≤
      ∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*negativeBlockWeight B q := by
  have hh := sum_le_sum hbound
  rw [←mul_sum,actual_negative_double_count] at hh
  have he := sum_le_sum (fun q (_ : q∈(univ : Finset (Fin b×Fin b)))=>negative_edge_cost_scaled B q)
  rw [←mul_sum] at he
  linarith

noncomputable def ordinaryOrSpecialProfile (B : Family b) (S : Finset Point) : Prop :=
    actualTightProfile B S∈ordinaryProfiles ∨
      actualTightProfile B S=[9,6,6,1] ∨ actualTightProfile B S=[8,8,5,1]

noncomputable def negativeLinkAllocation (B : Family b) (S : Finset Point) : ℤ := by
  classical
  exact if (through B S).card=13 ∧ 0≤orderedLinkDeviation B S then
    if ordinaryOrSpecialProfile B S then orderedLinkDeviation B S
    else if actualTightProfile B S=[9,7,5,1] then 8 else 0
  else 0

theorem actual_negative_link_nonneg (B : Family b) (S : Finset Point) :
    0≤lineOrderedNegativeEnergy B (through B S) := by
  unfold lineOrderedNegativeEnergy
  exact sum_nonneg (fun q _=>negative_block_weight_nonneg B q)

theorem actual_negative_allowance_local (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (hd : 0≤orderedLinkDeviation B S)
    (e : (↥(through B S)) ≃ PLabel) (hcanon : smallSignatureFamily B S e=planeSet) :
    4*negativeLinkAllocation B S≤lineOrderedNegativeEnergy B (through B S) := by
  classical
  have hocc : ∀ L∈planeSet,∃ z : Point,z∉S ∧ labeledSignature B S e z=L := by
    intro L hL
    have hLm : L∈smallSignatureFamily B S e := hcanon.symm ▸ hL
    obtain ⟨z,hz,he⟩ := mem_image.mp hLm
    exact ⟨z,(mem_sdiff.mp (mem_filter.mp hz).1).2,he⟩
  unfold negativeLinkAllocation
  rw [if_pos ⟨ht,hd⟩]
  by_cases hp : ordinaryOrSpecialProfile B S
  · rw [if_pos hp]
    change actualTightProfile B S∈ordinaryProfiles ∨ actualTightProfile B S=[9,6,6,1] ∨ actualTightProfile B S=[8,8,5,1] at hp
    rcases hp with hp|hp|hp
    · exact (actual_canonical_ordinary_energy_bound B h S hs ht hd e hocc hp).1
    · have he := (actual_special_profile_9661 B h S hs ht e hcanon hp).1
      have hdev := actual_profile_moment_exact B h S hs ht
      rw [hp] at hdev
      change orderedLinkDeviation B S=8 at hdev
      rcases he with he|he <;> omega
    · have he := (actual_special_profile_8851 B h S hs ht e hcanon hp).1
      have hdev := actual_profile_moment_exact B h S hs ht
      rw [hp] at hdev
      change orderedLinkDeviation B S=8 at hdev
      omega
  · rw [if_neg hp]
    by_cases hb : actualTightProfile B S=[9,7,5,1]
    · rw [if_pos hb]
      have he := (actual_special_profile_9751 B h S hs ht e hcanon hb).1
      omega
    · rw [if_neg hb]
      simpa using actual_negative_link_nonneg B S

-- Eliminate the distinctness predicate before specializing the finite
-- universe, so elaboration need not reduce the explicit Fin 120 universe.
theorem ordered_pair_distinct_generic {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α×α) (hp : p∈orderedPairs s) : p.1≠p.2 := by
  exact (mem_filter.mp hp).2

theorem actual_negative_allocated_global (B : Family b) (h : IsCovering B)
    (hplane : ∀ S : Finset Point, ∀ hs : S.card=2,
      ∀ ht : (through B S).card=13, 0≤orderedLinkDeviation B S →
      ∃ e : (↥(through B S)) ≃ PLabel,smallSignatureFamily B S e=planeSet) :
    (∑ p∈orderedPairs (univ : Finset Point),negativeLinkAllocation B ({p.1,p.2}:Finset Point))≤
      ∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*negativeBlockWeight B q := by
  classical
  apply global_negative_allocation_bound B (fun p=>negativeLinkAllocation B ({p.1,p.2}:Finset Point))
  intro p hp
  rcases p with ⟨x,y⟩
  have hne : x≠y := ordered_pair_distinct_generic (univ : Finset Point) (x,y) hp
  let S : Finset Point := {x,y}
  have hs : S.card=2 := by simp [S,hne]
  change 4*negativeLinkAllocation B S≤lineOrderedNegativeEnergy B (through B S)
  by_cases ht : (through B S).card=13 ∧ 0≤orderedLinkDeviation B S
  · obtain ⟨e,he⟩ := hplane S hs ht.1 ht.2
    exact actual_negative_allowance_local B h S hs ht.1 ht.2 e he
  · unfold negativeLinkAllocation
    rw [if_neg ht]
    simpa using actual_negative_link_nonneg B S

#print axioms global_negative_allocation_bound
#print axioms actual_negative_allocated_global
end DotLean001
