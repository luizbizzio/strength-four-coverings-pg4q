import DotLean001.PlaneRigidity
open Finset
open scoped BigOperators
namespace DotLean001
theorem other_four_set_is_line (E : Finset (Finset PLabel))
    (hE : E.card=13) (hsize : ∀ A∈E,A.card=4) (hdeg : ∀ v,supportDegree E v=4)
    (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (S : Finset PLabel) (hs : S.card=4) (hS : ∀ A∈E,(S∩A).Nonempty) :
    S∈E := by
  classical
  by_contra hnot
  have hbound (A : Finset PLabel) (hA : A∈E) : 1≤(S∩A).card ∧ (S∩A).card≤3 := by
    have hmin : 1≤(S∩A).card := card_pos.mpr (hS A hA)
    have hie : S∩A ⊆ S := inter_subset_left
    have hmax := card_le_card hie
    rw [hs] at hmax
    refine ⟨hmin,?_⟩
    by_contra hn
    have hc : (S∩A).card=4 := by omega
    have he : S∩A=S := eq_of_subset_of_card_le inter_subset_left (by rw [hc,hs])
    have hSA : S⊆A := by rw [←he]; exact inter_subset_right
    have hEq : S=A := eq_of_subset_of_card_le hSA (by rw [hs,hsize A hA])
    exact hnot (hEq.symm ▸ hA)
  have hsumI := intersection_degree_sum E S
  simp [hdeg,hs] at hsumI
  have Hun : E.biUnion (fun A => (S∩A).powersetCard 2) = S.powersetCard 2 := by
    ext P
    constructor
    · intro hP
      obtain ⟨A,hA,hp⟩ := mem_biUnion.mp hP
      obtain ⟨hsA,hc⟩ := mem_powersetCard.mp hp
      exact mem_powersetCard.mpr ⟨Subset.trans hsA inter_subset_left,hc⟩
    · intro hP
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hP
      have hu : P∈(univ : Finset PLabel).powersetCard 2 := mem_powersetCard.mpr ⟨subset_univ _,hc⟩
      rw [←all_label_pairs E hE hsize hdeg hmeet] at hu
      obtain ⟨A,hA,hAP⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨A,hA,mem_powersetCard.mpr ⟨subset_inter hsub (mem_powersetCard.mp hAP).1,hc⟩⟩
  have hdisj : (↑E : Set (Finset PLabel)).PairwiseDisjoint (fun A => (S∩A).powersetCard 2) := by
    intro A hA B hB hab
    simp only [Function.onFun,disjoint_left]
    intro P hP hQ
    obtain ⟨hsubA,hc⟩ := mem_powersetCard.mp hP
    obtain ⟨hsubB,_⟩ := mem_powersetCard.mp hQ
    have hsub : P⊆A∩B := subset_inter (Subset.trans hsubA inter_subset_right) (Subset.trans hsubB inter_subset_right)
    have hh := card_le_card hsub
    rw [linear_plane_intersections E hE hsize hdeg hmeet A B hA hB hab,hc] at hh
    omega
  have hsumP : (∑ A∈E,Nat.choose (S∩A).card 2)=6 := by
    have h := congrArg Finset.card Hun
    rw [card_biUnion hdisj] at h
    simp [card_powersetCard,hs] at h
    exact h
  have hscalar (r : Nat) (hl : 1≤r) (hu : r≤3) : 2*Nat.choose r 2≤3*(r-1) := by
    interval_cases r <;> decide
  have hsumE : (∑ A∈E,((S∩A).card-1))=3 := by
    have hEq : (∑ A∈E,(((S∩A).card-1)+1))=∑ A∈E,(S∩A).card := by
      apply sum_congr rfl
      intro A hA
      exact Nat.sub_add_cancel (hbound A hA).1
    rw [sum_add_distrib,hsumI] at hEq
    simp [hE] at hEq
    omega
  have h := sum_le_sum (fun A hA => hscalar (S∩A).card (hbound A hA).1 (hbound A hA).2)
  rw [←mul_sum,←mul_sum,hsumP,hsumE] at h
  omega
#print axioms other_four_set_is_line
end DotLean001
