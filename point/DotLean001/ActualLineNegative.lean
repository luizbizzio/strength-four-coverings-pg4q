import DotLean001.ActualLineMoments
import DotLean001.Scalar
open Finset
open scoped BigOperators
namespace DotLean001

def lineOrderedNegativeEnergy (B : Family b) (U : Finset (Fin b)) : ℤ :=
   ∑ q∈orderedPairs U, if orderedBlockDev B q<0 then
       orderedBlockDev B q*(orderedBlockDev B q-1) else 0

theorem ordered_dev_symm (B : Family b) (i j : Fin b) :
    orderedBlockDev B (i,j)=orderedBlockDev B (j,i) := by
  by_cases he : i=j
  · subst j
    rfl
  · simp [orderedBlockDev,he,Ne.symm he,Finset.inter_comm]

theorem line_degree_four_mem (B : Family b) (U : Finset (Fin b))
    (hU : U.card=4) (z : Point) (hz : linePointDegree B U z=4)
    (i : Fin b) (hi : i∈U) : z∈B i := by
  have hF : U.filter (fun j=>z∈B j)=U := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change U.card≤linePointDegree B U z
    omega
  have hi' : i∈U.filter (fun j=>z∈B j) := hF.symm ▸ hi
  exact (mem_filter.mp hi').2

theorem line_zero_three_positive (B : Family b) (h : IsCovering B) (U : Finset (Fin b))
    (hU : U.card=4) (hcover : ∀ z : Point, ∃ i∈U,z∈B i)
    (hc : 0<linePointCount B U 3) (hd : lineOrderedDeviation B U=0) :
    ∃ q∈orderedPairs U, 0<orderedBlockDev B q := by
  obtain ⟨hn2,hn3,hn4⟩ := line_zero_three_counts B h U hU hcover hc hd
  let T : Finset Point := univ.filter (fun z => linePointDegree B U z=3)
  let F : Finset Point := univ.filter (fun z => linePointDegree B U z=4)
  have ht : T.card=2 := hn3
  have hf : F.card=12 := hn4
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<T.card by omega)
  have h3x : linePointDegree B U x=3 := (mem_filter.mp hx).2
  have h3y : linePointDegree B U y=3 := (mem_filter.mp hy).2
  let Ux := U.filter (fun i=>x∈B i)
  let Uy := U.filter (fun i=>y∈B i)
  have hcx : Ux.card=3 := h3x
  have hcy : Uy.card=3 := h3y
  have hsub : Ux∪Uy⊆U := union_subset (filter_subset _ _) (filter_subset _ _)
  have hu := card_le_card hsub
  have hi := card_union_add_card_inter Ux Uy
  have hcap : 1<(Ux∩Uy).card := by omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hcap
  have hi1 := mem_filter.mp (mem_inter.mp hi).1
  have hi2 := mem_filter.mp (mem_inter.mp hi).2
  have hj1 := mem_filter.mp (mem_inter.mp hj).1
  have hj2 := mem_filter.mp (mem_inter.mp hj).2
  have hxF : x∉F := by simp [F,h3x]
  have hyF : y∉F := by simp [F,h3y]
  have hcommon : F⊆B i∩B j := by
    intro z hz
    have h4 : linePointDegree B U z=4 := (mem_filter.mp hz).2
    exact mem_inter.mpr ⟨line_degree_four_mem B U hU z h4 i hi1.1,
      line_degree_four_mem B U hU z h4 j hj1.1⟩
  have hsub' : insert x (insert y F) ⊆ B i∩B j := by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|hz
    · exact mem_inter.mpr ⟨hi1.2,hj1.2⟩
    · exact mem_inter.mpr ⟨hi2.2,hj2.2⟩
    · exact hcommon hz
  have hxn : x∉insert y F := by simp [hxy,hxF]
  have hc14 : (insert x (insert y F)).card=14 := by
    rw [card_insert_of_not_mem hxn,card_insert_of_not_mem hyF,hf]
  have hge := card_le_card hsub'
  rw [hc14] at hge
  have hr : (14:ℤ)≤((B i∩B j).card:ℤ) := by exact_mod_cast hge
  refine ⟨(i,j),(ordered_pair_mem U i j).mpr ⟨hi1.1,hj1.1,hij⟩,?_⟩
  simp [orderedBlockDev,hij]
  omega

theorem line_three_negative (B : Family b) (h : IsCovering B) (U : Finset (Fin b))
    (hU : U.card=4) (hcover : ∀ z : Point, ∃ i∈U,z∈B i)
    (hc : 0<linePointCount B U 3) :
    ∃ q∈orderedPairs U, orderedBlockDev B q<0 := by
  by_contra! hn
  have hnonneg : 0≤lineOrderedDeviation B U := by
    exact sum_nonneg (fun q hq=>hn q hq)
  have hle := (actual_line_bound B h U hU hcover).2 hc
  have hd : lineOrderedDeviation B U=0 := le_antisymm hle hnonneg
  obtain ⟨q,hq,hpos⟩ := line_zero_three_positive B h U hU hcover hc hd
  have hsum : (∑ r∈orderedPairs U,(0:ℤ))<∑ r∈orderedPairs U,orderedBlockDev B r :=
     sum_lt_sum (fun r hr=>hn r hr) ⟨q,hq,hpos⟩
  simp only [sum_const_zero] at hsum
  exact (ne_of_gt hsum) hd

theorem lineNegativeEnergy_nonneg (B : Family b) (U : Finset (Fin b)) :
    0≤lineOrderedNegativeEnergy B U := by
  unfold lineOrderedNegativeEnergy
  apply sum_nonneg
  intro q hq
  split
  · exact triangular_scaled_nonnegative _
  · norm_num

theorem line_three_energy_ge_four (B : Family b) (h : IsCovering B) (U : Finset (Fin b))
    (hU : U.card=4) (hcover : ∀ z : Point, ∃ i∈U,z∈B i)
    (hc : 0<linePointCount B U 3) :
    4≤lineOrderedNegativeEnergy B U := by
  obtain ⟨⟨i,j⟩,hq,hh⟩ := line_three_negative B h U hU hcover hc
  obtain ⟨hi,hj,hij⟩ := (ordered_pair_mem U i j).mp hq
  let q : Fin b×Fin b := (i,j)
  let r : Fin b×Fin b := (j,i)
  have hqr : q≠r := by
    intro he
    exact hij (congrArg Prod.fst he)
  have hr : r∈orderedPairs U := (ordered_pair_mem U j i).mpr ⟨hj,hi,Ne.symm hij⟩
  let f := fun q : Fin b×Fin b =>
    if orderedBlockDev B q<0 then orderedBlockDev B q*(orderedBlockDev B q-1) else 0
  have hf : ∀ q,0≤f q := by
    intro x
    unfold f
    split
    · exact triangular_scaled_nonnegative _
    · norm_num
  have hneg : orderedBlockDev B r<0 := by dsimp [r]; rw [ordered_dev_symm B j i]; exact hh
  have h2 (x : ℤ) (hx : x<0) : 2≤x*(x-1) := by
    have hmul := mul_nonneg_of_nonpos_of_nonpos (show x+1≤0 by omega) (show x-2≤0 by omega)
    nlinarith
  have hq2 : 2≤f q := by simp [f,q,hh,h2 _ hh]
  have hr2 : 2≤f r := by simp [f,hneg,h2 _ hneg]
  have hsub : ({q,r}:Finset (Fin b×Fin b))⊆orderedPairs U := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x)
  rw [sum_insert (by simp [hqr]),sum_singleton] at hsum
  change f q+f r≤lineOrderedNegativeEnergy B U at hsum
  omega
#print axioms line_three_negative
#print axioms line_three_energy_ge_four
end DotLean001
