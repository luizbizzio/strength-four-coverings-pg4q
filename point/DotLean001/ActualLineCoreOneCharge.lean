import DotLean001.ActualLineCoreExcessOne
open Finset
open scoped BigOperators
namespace DotLean001

theorem line_deviation_as_full_sum (B : Family b) (Q : Finset (Fin b)) :
    lineOrderedDeviation B Q=∑ i∈Q,∑ j∈Q,orderedBlockDev B (i,j) := by
  unfold lineOrderedDeviation orderedPairs
  rw [sum_filter,←Finset.sum_product' Q Q (fun i j=>orderedBlockDev B (i,j))]
  apply sum_congr rfl
  intro q hq
  rcases q with ⟨i,j⟩
  by_cases he : i=j <;> simp [he,orderedBlockDev]

theorem line_deviation_insert (B : Family b) (Q : Finset (Fin b)) (i : Fin b) (hi : i∉Q) :
    lineOrderedDeviation B (insert i Q)=lineOrderedDeviation B Q+
      2*(∑ j∈Q,orderedBlockDev B (i,j)) := by
  rw [line_deviation_as_full_sum,line_deviation_as_full_sum]
  rw [sum_insert hi,sum_insert hi]
  have hh (j : Fin b) (hj : j∈Q) :
      (∑ k∈insert i Q,orderedBlockDev B (j,k))=
        orderedBlockDev B (i,j)+∑ k∈Q,orderedBlockDev B (j,k) := by
    rw [sum_insert hi,ordered_dev_symm B j i]
  rw [sum_congr rfl hh,sum_add_distrib]
  simp [orderedBlockDev]
  ring

theorem actual_core_external_pair_positive (B : Family b) (Q : Finset (Fin b))
    (hQ : IsActualCore B Q) (i : Fin b) (hi : i∉Q) (P : Finset Point)
    (hP : P⊆B i∩commonCorePoints B Q) : 13<(through B P).card := by
  have hQsub : Q⊆through B P := core_common_pair_through_subset B Q P
    (Subset.trans hP inter_subset_right)
  have hiP : i∈through B P := mem_filter.mpr ⟨mem_univ _,Subset.trans hP inter_subset_left⟩
  have hsub : insert i Q⊆through B P := by
    intro j hj
    simp only [mem_insert] at hj
    rcases hj with rfl|hj
    · exact hiP
    · exact hQsub hj
  have hcard := card_le_card hsub
  rw [card_insert_of_not_mem hi,(actual_core_card B Q hQ).1] at hcard
  omega

theorem actual_core_external_positive_count (B : Family b) (Q : Finset (Fin b))
    (hQ : IsActualCore B Q) (i : Fin b) (hi : i∉Q) :
    Nat.choose (B i∩commonCorePoints B Q).card 2 ≤(corePositivePairs B Q).card := by
  have hsub : ((B i∩commonCorePoints B Q).powersetCard 2)⊆corePositivePairs B Q := by
    intro P hp
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.trans hsub inter_subset_right,hcard⟩,
      actual_core_external_pair_positive B Q hQ i hi P hsub⟩
  have hh := card_le_card hsub
  rw [card_powersetCard] at hh
  exact hh

theorem core_excess_one_numerical (m n : Nat) (hm2 : 2≤ m) (hm4 : m≤4)
    (hn1 : 1≤ n) (hn6 : n≤6) (hchoose : Nat.choose m 2≤ n)
    (d J : ℝ) (hd : d≤26+2*(9*(m:ℝ)-5))
    (hJ : J≤26*(6-(n:ℝ))/(n:ℝ)) : d+J≤182 := by
  interval_cases m <;> interval_cases n <;> norm_num [Nat.choose] at * <;> linarith

theorem actual_core_excess_one_capacity (B : Family 120) (h : IsCovering B)
    (Q : Finset (Fin 120)) (hQ : IsActualCore B Q)
    (S : Finset Point) (hs : S.card=2) (hS : S⊆commonCorePoints B Q)
    (h14 : (through B S).card=14)
    (J : ℝ)
    (hJ : J≤26*(6-((corePositivePairs B Q).card:ℝ))/((corePositivePairs B Q).card:ℝ)) :
    (orderedLinkDeviation B S:ℝ)+J≤182 := by
  have hsub := core_common_pair_through_subset B Q S hS
  have hQc := (actual_core_card B Q hQ).1
  have hdiff : ((through B S)\Q).card=1 := by rw [card_sdiff hsub,h14,hQc]
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<((through B S)\Q).card)
  obtain ⟨hiS,hiQ⟩ := mem_sdiff.mp hi
  have he : through B S=insert i Q := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro j hj
      simp only [mem_insert] at hj
      rcases hj with rfl|hj
      · exact hiS
      · exact hsub hj
    · rw [h14,card_insert_of_not_mem hiQ,hQc]
  have hdecomp : orderedLinkDeviation B S=lineOrderedDeviation B Q+
        2*(∑ j∈Q,orderedBlockDev B (i,j)) := by
    have hh : lineOrderedDeviation B (through B S)=orderedLinkDeviation B S := by
      unfold lineOrderedDeviation orderedLinkDeviation
      apply sum_congr rfl
      intro q hq
      rcases q with ⟨x,y⟩
      simp [orderedBlockDev,((ordered_pair_mem (through B S) x y).mp hq).2.2]
    rw [←hh,he,line_deviation_insert B Q i hiQ]
  let m := (B i∩commonCorePoints B Q).card
  have hm2 : 2≤ m := by
    have hSsub : S⊆B i∩commonCorePoints B Q := subset_inter ((mem_filter.mp hiS).2) hS
    have hh := card_le_card hSsub
    rwa [hs] at hh
  have hm4 : m≤4 := by
    have hh := card_le_card (inter_subset_right : B i∩commonCorePoints B Q⊆commonCorePoints B Q)
    rw [(actual_core_card B Q hQ).2] at hh
    exact hh
  let n := (corePositivePairs B Q).card
  have hn1 : 1≤ n := card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS,hs⟩,by omega⟩⟩
  have hn6 : n≤6 := core_positive_card_at_most_six B Q hQ
  have hchoose : Nat.choose m 2≤ n := actual_core_external_positive_count B Q hQ i hiQ
  have hsum := core_external_intersection_sum B h Q hQ i
  change (∑ j∈Q,(B i∩B j).card)≤164+9*m at hsum
  have hc : (∑ j∈Q,orderedBlockDev B (i,j))≤9*(m:ℤ)-5 := by
    have ht (j : Fin 120) (hj : j∈Q) :
        orderedBlockDev B (i,j)=((B i∩B j).card:ℤ)-13 := by
      have hne : i≠j := fun hh=>hiQ (hh.symm ▸ hj)
      simp [orderedBlockDev,hne]
    rw [sum_congr rfl ht,sum_sub_distrib]
    simp [hQc,nsmul_eq_mul]
    have hsumZ : (∑ j∈Q,((B i∩B j).card:ℤ))≤164+9*(m:ℤ) := by exact_mod_cast hsum
    omega
  have hd := core_line_deviation_le26 B h Q hQ
  have hD : orderedLinkDeviation B S≤26+2*(9*(m:ℤ)-5) := by omega
  have hDR : (orderedLinkDeviation B S:ℝ)≤26+2*(9*(m:ℝ)-5) := by exact_mod_cast hD
  exact core_excess_one_numerical m n hm2 hm4 hn1 hn6 hchoose _ J hDR hJ
#print axioms actual_core_excess_one_capacity
end DotLean001
