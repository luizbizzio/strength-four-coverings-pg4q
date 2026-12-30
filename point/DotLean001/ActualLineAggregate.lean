import DotLean001.ActualLineNegative
import DotLean001.ThreeLineBounds
open Finset
open scoped BigOperators
namespace DotLean001

def actualThreeLines (B : Family b) (E : Finset (Finset (Fin b))) : Finset (Finset (Fin b)) :=
  E.filter (fun L => 0<linePointCount B L 3)

theorem signature_line_covers (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (z : Point) (hz : z∉S)
    (hL : (linkSignature B S z).card=4) :
    ∀ w : Point, ∃ i∈linkSignature B S z,w∈B i := by
  intro w
  by_cases hws : w∈S
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0<(linkSignature B S z).card by omega)
    have hp : i∈through B S := signature_subset B S z hi
    exact ⟨i,hi,(mem_filter.mp hp).2 hws⟩
  · by_cases hwz : w=z
    · subst w
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<(linkSignature B S z).card by omega)
      have hh : insert z S⊆B i := (mem_filter.mp hi).2
      exact ⟨i,hi,hh (mem_insert_self _ _)⟩
    · obtain ⟨i,hi⟩ := signatures_meet B h S hs z w hz hws (Ne.symm hwz)
      have hh : insert w S⊆B i := (mem_filter.mp (mem_inter.mp hi).2).2
      exact ⟨i,(mem_inter.mp hi).1,hh (mem_insert_self _ _)⟩

theorem line_degree_as_signature_intersection (B : Family b) (S : Finset Point)
    (L : Finset (Fin b)) (hL : L⊆through B S) (z : Point) :
    linePointDegree B L z=(L∩linkSignature B S z).card := by
  unfold linePointDegree
  congr 1
  ext i
  simp only [mem_filter,mem_inter,linkSignature,through,mem_univ,true_and,insert_subset_iff]
  constructor
  · rintro ⟨hi,hz⟩
    exact ⟨hi,hz,(mem_filter.mp (hL hi)).2⟩
  · rintro ⟨hi,hz,_⟩
    exact ⟨hi,hz⟩

theorem three_lines_in_actual (B : Family b) (S : Finset Point)
    (E : Finset (Finset (Fin b))) (hE : ∀ L∈E,L⊆through B S) (z : Point) :
    E.filter (fun L=>(L∩linkSignature B S z).card=3) ⊆ actualThreeLines B E := by
  intro L hL
  obtain ⟨hLE,hthree⟩ := mem_filter.mp hL
  apply mem_filter.mpr
  refine ⟨hLE,?_⟩
  unfold linePointCount
  apply card_pos.mpr
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,(line_degree_as_signature_intersection B S L (hE L hLE) z).trans hthree⟩⟩

theorem actual_line_pairs_partition {α : Type*} [DecidableEq α]
    (Q : Finset α) (E : Finset (Finset α))
    (hsub : ∀ L∈E,L⊆Q)
    (hcover : ∀ i∈Q,∀ j∈Q,i≠j→∃ L∈E,i∈L ∧ j∈L)
    (hlinear : ∀ L∈E,∀ K∈E,L≠K→(L∩K).card≤1) :
    (E.biUnion orderedPairs=orderedPairs Q) ∧
      (↑E : Set (Finset α)).PairwiseDisjoint orderedPairs := by
  constructor
  · ext q
    rcases q with ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨L,hL,hq⟩ := mem_biUnion.mp h
      obtain ⟨hi,hj,hij⟩ := (ordered_pair_mem L i j).mp hq
      exact (ordered_pair_mem Q i j).mpr ⟨hsub L hL hi,hsub L hL hj,hij⟩
    · intro h
      obtain ⟨hi,hj,hij⟩ := (ordered_pair_mem Q i j).mp h
      obtain ⟨L,hL,hiL,hjL⟩ := hcover i hi j hj hij
      exact mem_biUnion.mpr ⟨L,hL,(ordered_pair_mem L i j).mpr ⟨hiL,hjL,hij⟩⟩
  · intro L hL K hK hLK
    simp only [Function.onFun,disjoint_left]
    intro q hqL hqK
    rcases q with ⟨i,j⟩
    obtain ⟨hiL,hjL,hij⟩ := (ordered_pair_mem L i j).mp hqL
    obtain ⟨hiK,hjK,_⟩ := (ordered_pair_mem K i j).mp hqK
    have hsubset : ({i,j}:Finset α)⊆L∩K := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_inter.mpr ⟨hiL,hiK⟩
      · exact mem_inter.mpr ⟨hjL,hjK⟩
    have hcard := card_le_card hsubset
    simp [hij] at hcard
    have hh := hlinear L hL K hK hLK
    omega

theorem actual_link_deviation_as_line_sum (B : Family b) (S : Finset Point)
    (E : Finset (Finset (Fin b)))
    (hpart : E.biUnion orderedPairs=orderedPairs (through B S))
    (hdisjoint : (↑E : Set (Finset (Fin b))).PairwiseDisjoint orderedPairs) :
    orderedLinkDeviation B S=∑ L∈E,lineOrderedDeviation B L := by
  unfold orderedLinkDeviation lineOrderedDeviation
  rw [←sum_biUnion hdisjoint,hpart]
  apply sum_congr rfl
  intro q hq
  rcases q with ⟨i,j⟩
  have hn := ((ordered_pair_mem (through B S) i j).mp hq).2.2
  simp [orderedBlockDev,hn]

theorem actual_link_negative_as_line_sum (B : Family b) (S : Finset Point)
    (E : Finset (Finset (Fin b)))
    (hpart : E.biUnion orderedPairs=orderedPairs (through B S))
    (hdisjoint : (↑E : Set (Finset (Fin b))).PairwiseDisjoint orderedPairs) :
    lineOrderedNegativeEnergy B (through B S)=∑ L∈E,lineOrderedNegativeEnergy B L := by
  unfold lineOrderedNegativeEnergy
  rw [←sum_biUnion hdisjoint,hpart]

theorem actual_link_line_bounds (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (E : Finset (Finset (Fin b))) (hE : E.card=13)
    (hsize : ∀ L∈E,L.card=4)
    (hocc : ∀ L∈E, ∃ z : Point,z∉S ∧ linkSignature B S z=L)
    (hpart : E.biUnion orderedPairs=orderedPairs (through B S))
    (hdisjoint : (↑E : Set (Finset (Fin b))).PairwiseDisjoint orderedPairs) :
    orderedLinkDeviation B S≤26-2*((actualThreeLines B E).card:ℤ) ∧
    4*((actualThreeLines B E).card:ℤ)≤lineOrderedNegativeEnergy B (through B S) := by
  have hcov (L : Finset (Fin b)) (hL : L∈E) : ∀ z : Point,∃ i∈L,z∈B i := by
    obtain ⟨x,hx,he⟩ := hocc L hL
    rw [←he]
    exact signature_line_covers B h S hs x hx (by rw [he]; exact hsize L hL)
  let f := fun L : Finset (Fin b) => if 0<linePointCount B L 3 then (1:ℤ) else 0
  have hf : (∑ L∈E,f L)=((actualThreeLines B E).card:ℤ) := by
    unfold f actualThreeLines
    rw [←sum_filter]
    simp
  have hd (L : Finset (Fin b)) (hL : L∈E) : lineOrderedDeviation B L ≤ 2-2*f L := by
    obtain ⟨ha,hb⟩ := actual_line_bound B h L (hsize L hL) (hcov L hL)
    unfold f
    split
    next hp => norm_num; exact hb hp
    next _ => norm_num; exact ha
  have he (L : Finset (Fin b)) (hL : L∈E) : 4*f L≤lineOrderedNegativeEnergy B L := by
    unfold f
    split
    next hp =>
      norm_num
      exact line_three_energy_ge_four B h L (hsize L hL) (hcov L hL) hp
    next _ => norm_num; exact lineNegativeEnergy_nonneg B L
  have hds := sum_le_sum hd
  have hes := sum_le_sum he
  rw [actual_link_deviation_as_line_sum B S E hpart hdisjoint,
      actual_link_negative_as_line_sum B S E hpart hdisjoint]
  simp only [sum_sub_distrib,←mul_sum,hf] at hds hes
  simp [hE,nsmul_eq_mul] at hds
  exact ⟨hds,hes⟩
#print axioms actual_link_line_bounds
end DotLean001
