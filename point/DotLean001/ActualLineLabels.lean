import DotLean001.ActualLinkLabels
import DotLean001.ActualLineProfile
import DotLean001.ThreeLineBound6
import DotLean001.ThreeLineBound7
import DotLean001.ThreeLineBound8
import DotLean001.PlaneFacts
open Finset
open scoped BigOperators
namespace DotLean001

def unlabelEmbedding (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) : PLabel↪Fin b :=
  e.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

def unlabelSignature (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (A : Sig) : Finset (Fin b) :=
  A.map (unlabelEmbedding B S e)

def actualCanonicalLines (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) : Finset (Finset (Fin b)) :=
  planeSet.image (unlabelSignature B S e)

theorem unlabel_injective (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) :
    Function.Injective (unlabelSignature B S e) := by
  intro A C he
  ext v
  have h (D : Sig) : (unlabelEmbedding B S e v)∈unlabelSignature B S e D ↔ v∈D := by
    unfold unlabelSignature
    constructor
    · intro hv
      obtain ⟨w,hw,hwe⟩ := mem_map.mp hv
      have hh := (unlabelEmbedding B S e).injective hwe
      exact hh ▸ hw
    · intro hv
      exact mem_map.mpr ⟨v,hv,rfl⟩
  rw [←h A,←h C,he]

theorem unlabel_subset_through (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (A : Sig) :
    unlabelSignature B S e A⊆through B S := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
  exact (e.symm v).property

theorem unlabel_labeled_signature (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (z : Point) :
    unlabelSignature B S e (labeledSignature B S e z)=linkSignature B S z := by
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact (mem_labeledSignature B S e z v).mp hv
  · intro hi
    let v := e ⟨i,signature_subset B S z hi⟩
    refine mem_map.mpr ⟨v,?_ ,?_⟩
    · apply (mem_labeledSignature B S e z v).mpr
      simpa [v] using hi
    · simp [unlabelEmbedding,v]

theorem unlabel_inter (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (A C : Sig) :
    unlabelSignature B S e (A∩C)=unlabelSignature B S e A∩unlabelSignature B S e C := by
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    obtain ⟨hvA,hvC⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨mem_map.mpr ⟨v,hvA,rfl⟩,mem_map.mpr ⟨v,hvC,rfl⟩⟩
  · intro hi
    obtain ⟨hiA,hiC⟩ := mem_inter.mp hi
    obtain ⟨v,hv,hvi⟩ := mem_map.mp hiA
    obtain ⟨w,hw,hwi⟩ := mem_map.mp hiC
    have he := (unlabelEmbedding B S e).injective (hvi.trans hwi.symm)
    subst w
    exact mem_map.mpr ⟨v,mem_inter.mpr ⟨hv,hw⟩,hvi⟩

theorem canonical_two_lines_inter_le_one (A C : Sig) (hA : A∈planeSet) (hC : C∈planeSet) (hne : A≠C) :
    (A∩C).card≤1 := by
  by_contra! hn
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hn
  let F := planeSet.filter (fun L=>i∈L ∧ j∈L)
  have hc : F.card=1 := plane_pair_unique i j hij
  have hAF : A∈F := mem_filter.mpr ⟨hA,(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩
  have hCF : C∈F := mem_filter.mpr ⟨hC,(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩
  have hh : ({A,C}:Finset Sig)⊆F := by
    intro L hL
    simp only [mem_insert,mem_singleton] at hL
    rcases hL with rfl|rfl <;> assumption
  have hcard := card_le_card hh
  simp [hne,hc] at hcard

theorem actual_canonical_partition (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) :
    ((actualCanonicalLines B S e).biUnion orderedPairs=orderedPairs (through B S)) ∧
    (↑(actualCanonicalLines B S e) : Set (Finset (Fin b))).PairwiseDisjoint orderedPairs := by
  apply actual_line_pairs_partition
  · intro A hA
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
    exact unlabel_subset_through B S e L
  · intro i hi j hj hij
    let u := e ⟨i,hi⟩
    let v := e ⟨j,hj⟩
    have huv : u≠v := by
      intro he
      have hh := e.injective he
      exact hij (congrArg Subtype.val hh)
    have hc := plane_pair_unique u v huv
    obtain ⟨L,hL⟩ := card_pos.mp (show 0<(planeSet.filter (fun L=>u∈L ∧ v∈L)).card by omega)
    refine ⟨unlabelSignature B S e L,mem_image.mpr ⟨L,(mem_filter.mp hL).1,rfl⟩,?_ ,?_⟩
    · exact mem_map.mpr ⟨u,(mem_filter.mp hL).2.1,by simp [unlabelEmbedding,u]⟩
    · exact mem_map.mpr ⟨v,(mem_filter.mp hL).2.2,by simp [unlabelEmbedding,v]⟩
  · intro A hA C hC hne
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hC
    have hLK : L≠K := by intro he; apply hne; rw [he]
    rw [←unlabel_inter B S e]
    unfold unlabelSignature
    rw [card_map]
    exact canonical_two_lines_inter_le_one L K hL hK hLK

theorem actual_canonical_line_bounds (B : Family b) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (e : (↥(through B S)) ≃ PLabel)
    (hocc : ∀ L∈planeSet,∃ z : Point,z∉S ∧ labeledSignature B S e z=L) :
    orderedLinkDeviation B S≤26-2*((actualThreeLines B (actualCanonicalLines B S e)).card:ℤ) ∧
    4*((actualThreeLines B (actualCanonicalLines B S e)).card:ℤ)≤lineOrderedNegativeEnergy B (through B S) := by
  have hpart := actual_canonical_partition B S e
  apply actual_link_line_bounds B h S hs _ ?_ ?_ ?_ hpart.1 hpart.2
  · unfold actualCanonicalLines
    rw [card_image_of_injective _ (unlabel_injective B S e),plane_count]
  · intro A hA
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
    unfold unlabelSignature
    rw [card_map]
    exact plane_lines_size L hL
  · intro A hA
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hA
    obtain ⟨z,hz,he⟩ := hocc L hL
    exact ⟨z,hz,by rw [←he,unlabel_labeled_signature]⟩

theorem actual_canonical_three_transfer (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (z : Point) :
    (threeLines (labeledSignature B S e z)).card≤
      (actualThreeLines B (actualCanonicalLines B S e)).card := by
  have hh : (threeLines (labeledSignature B S e z)).image (unlabelSignature B S e) ⊆
    (actualCanonicalLines B S e).filter (fun L=>(L∩linkSignature B S z).card=3) := by
    intro L hL
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hL
    obtain ⟨hApl,hAthree⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨mem_image.mpr ⟨A,hApl,rfl⟩,?_⟩
    rw [←unlabel_labeled_signature B S e z,←unlabel_inter B S e]
    unfold unlabelSignature
    rw [card_map]
    exact hAthree
  have he : ∀ L∈actualCanonicalLines B S e,L⊆through B S := by
    intro L hL
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hL
    exact unlabel_subset_through B S e A
  have hsub := Subset.trans hh (three_lines_in_actual B S _ he z)
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (unlabel_injective B S e)] at hc
  exact hc
#print axioms actual_canonical_line_bounds
#print axioms actual_canonical_three_transfer
end DotLean001
