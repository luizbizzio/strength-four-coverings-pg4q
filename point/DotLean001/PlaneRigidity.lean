import DotLean001.RigidityCount
open Finset
open scoped BigOperators
namespace DotLean001

theorem intersection_degree_sum (E : Finset (Finset PLabel)) (A : Finset PLabel) :
    (∑ B∈E,(A∩B).card) = ∑ v∈A,supportDegree E v := by
  have hl (B : Finset PLabel) : (A∩B).card =
      ∑ v∈A, if v∈B then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hf : A.filter (fun v => v∈B) = A∩B := by ext v; simp
    rw [hf]
    simp
  simp_rw [hl]
  rw [sum_comm]
  unfold supportDegree
  apply sum_congr rfl
  intro v hv
  rw [←sum_filter]
  simp

theorem linear_plane_intersections (E : Finset (Finset PLabel))
    (hE : E.card=13) (hsize : ∀ A∈E,A.card=4) (hdeg : ∀ v,supportDegree E v=4)
    (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (A B : Finset PLabel) (hA : A∈E) (hB : B∈E) (hab : A≠B) :
    (A∩B).card=1 := by
  have hs := intersection_degree_sum E A
  simp [hdeg,hsize A hA] at hs
  have hsum : (∑ X∈E.erase A,(A∩X).card)=12 := by
    have h := sum_erase_add E (fun X => (A∩X).card) hA
    simp [hsize A hA] at h
    omega
  have hcard : (E.erase A).card=12 := by rw [card_erase_of_mem hA,hE]
  have hmin : ∀ X∈E.erase A,1≤(A∩X).card := by
    intro X hX
    exact card_pos.mpr (hmeet A hA X (mem_erase.mp hX).2)
  have hBe : B∈E.erase A := mem_erase.mpr ⟨Ne.symm hab,hB⟩
  have hBmin := hmin B hBe
  by_contra hnot
  have hlt : 1<(A∩B).card := by omega
  have htot : (∑ X∈E.erase A,(1:Nat)) < ∑ X∈E.erase A,(A∩X).card :=
    sum_lt_sum hmin ⟨B,hBe,hlt⟩
  simp [hcard,hsum] at htot

theorem all_label_pairs (E : Finset (Finset PLabel))
    (hE : E.card=13) (hsize : ∀ A∈E,A.card=4) (hdeg : ∀ v,supportDegree E v=4)
    (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty) :
    E.biUnion (fun A => A.powersetCard 2)=(univ : Finset PLabel).powersetCard 2 := by
  have hsub : E.biUnion (fun A => A.powersetCard 2) ⊆ (univ : Finset PLabel).powersetCard 2 := by
    intro P hP
    obtain ⟨A,hA,hp⟩ := mem_biUnion.mp hP
    exact mem_powersetCard.mpr ⟨subset_univ P,(mem_powersetCard.mp hp).2⟩
  have hdisj : (↑E : Set (Finset PLabel)).PairwiseDisjoint (fun A => A.powersetCard 2) := by
    intro A hA B hB hab
    simp only [Function.onFun,disjoint_left]
    intro P hP hQ
    obtain ⟨hsA,hc⟩ := mem_powersetCard.mp hP
    obtain ⟨hsB,_⟩ := mem_powersetCard.mp hQ
    have hi : P⊆A∩B := subset_inter hsA hsB
    have hl := card_le_card hi
    have hAB := linear_plane_intersections E hE hsize hdeg hmeet A B hA hB hab
    omega
  have hleft : (E.biUnion (fun A => A.powersetCard 2)).card=78 := by
    rw [card_biUnion hdisj]
    simp_rw [card_powersetCard]
    have h : (∑ A∈E, Nat.choose A.card 2)=∑ _A∈E,(6:Nat) := by
      apply sum_congr rfl
      intro A hA
      rw [hsize A hA]
      decide
    rw [h]
    simp [hE]
  have hright : ((univ : Finset PLabel).powersetCard 2).card=78 := by
    simp [card_powersetCard]
    decide
  exact eq_of_subset_of_card_le hsub (by rw [hleft,hright])

#print axioms intersection_degree_sum
#print axioms linear_plane_intersections
#print axioms all_label_pairs
end DotLean001
