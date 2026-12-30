import DotLean001.ActualChargePositiveEdges
import DotLean001.ActualLineCrossEnergy
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

-- The second largest signature in type B has size 11.  Residuals are
-- directed to cross edges exactly when this point has a tight neighbor
-- among the two fixed points of the source link.
def hasTightSecondNeighbor (B : Family b) (S : Finset Point) : Prop :=
  ∃ w∉S,(linkSignature B S w).card=11 ∧
    ∃ x∈S,(through B ({x,w}:Finset Point)).card=13

def BEdgeResidualEligible (B : Family b) (S : Finset Point) : Prop :=
  (through B S).card=13 ∧ 0≤orderedLinkDeviation B S ∧
    actualTightProfile B S=[9,7,5,1] ∧ hasTightSecondNeighbor B S

noncomputable def BPositiveEdgeResidual (B : Family b) (S : Finset Point) : ℤ := by
  classical
  exact if BEdgeResidualEligible B S then 2 else 0

noncomputable def BCrossResidualPairs (B : Family b) : Finset (Point×Point) := by
  classical
  exact (orderedPairs (univ : Finset Point)).filter
     (fun p=>BEdgeResidualEligible B ({p.1,p.2}:Finset Point))

theorem oriented_B_cross_use_exists (B : Family b) (h : IsCovering B)
    (x y z w : Point) (hxy : x≠y) (hz : z∉({x,y}:Finset Point))
    (hw : w∉({x,y}:Finset Point)) (hzw : z≠w)
    (hS : (through B ({x,y}:Finset Point)).card=13)
    (hT : (through B ({x,w}:Finset Point)).card=13)
    (hfull : (linkSignature B ({x,y}:Finset Point) z).card=13)
    (hsecond : (linkSignature B ({x,y}:Finset Point) w).card=11) :
    ∃ uses : Finset (Fin b×Fin b),48≤(∑ q∈uses,positiveBlockWeight B q) ∧
      ∀ q∈uses,(x,y)∈orientedUseCandidates B q ∧ (y,x)∈orientedUseCandidates B q := by
  classical
  let S : Finset Point := {x,y}
  let T : Finset Point := {x,w}
  let C : Finset Point := insert z (insert w S)
  let Q := through B S
  let R := through B T
  let U := Q∩R
  let V := Q\U
  let W := R\U
  have hs : S.card=2 := by simp [S,hxy]
  have hxw : x≠w := by intro he; subst w; exact hw (by simp)
  have ht : T.card=2 := by simp [T,hxw]
  have hz' : z∉insert w S := by simp [hzw,hz,S]
  have hc : C.card=4 := by
    unfold C
    rw [card_insert_of_not_mem hz',card_insert_of_not_mem hw,hs]
  have hSC : S⊆C := Subset.trans (subset_insert w S) (subset_insert z _)
  have hTC : T⊆C := by
    intro a ha
    have he : a=x ∨ a=w := by simpa [T] using ha
    rcases he with rfl|rfl <;> simp [C,S]
  have huEq : U=linkSignature B S w := by
    ext i
    simp only [U,Q,R,S,T,mem_inter,linkSignature,through,
      mem_filter,mem_univ,true_and,insert_subset_iff,singleton_subset_iff]
    tauto
  have hU : U.card=11 := by rw [huEq]; exact hsecond
  have hfullEq : linkSignature B S z=Q := by
    apply eq_of_subset_of_card_le (signature_subset B S z)
    change (through B ({x,y}:Finset Point)).card≤(linkSignature B ({x,y}:Finset Point) z).card
    omega
  have hcontain : ∀ i∈U,C⊆B i := by
    intro i hi
    have hiQ := (mem_inter.mp hi).1
    have hiR := (mem_inter.mp hi).2
    have hiS : S⊆B i := (mem_filter.mp hiQ).2
    have hiT : T⊆B i := (mem_filter.mp hiR).2
    have hiZ : i∈linkSignature B S z := hfullEq.symm ▸ hiQ
    have hzB : z∈B i := (mem_filter.mp hiZ).2 (mem_insert_self _ _)
    have hwB : w∈B i := hiT (by simp [T])
    intro a ha
    change a∈insert z (insert w S) at ha
    simp only [mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact hzB
    · exact hwB
    · exact hiS ha
  have hEnergy := actual_cross_energy_lower B h S T C hs ht hc hSC hTC hS hT hU hcontain
  refine ⟨V.product W,?_ ,?_⟩
  · have hprod : (∑ q∈V.product W,positiveBlockWeight B q)=
        ∑ i∈V,∑ j∈W,positiveBlockWeight B (i,j) :=
      Finset.sum_product' V W (fun i j=>positiveBlockWeight B (i,j))
    rw [hprod]
    exact hEnergy
  · intro q hq
    rcases q with ⟨i,j⟩
    obtain ⟨hi,hj⟩ := mem_product.mp hq
    have hiQ := (mem_sdiff.mp hi).1
    have hjR := (mem_sdiff.mp hj).1
    have hjnotU := (mem_sdiff.mp hj).2
    have hiS : S⊆B i := (mem_filter.mp hiQ).2
    have hjT : T⊆B j := (mem_filter.mp hjR).2
    have hxI : x∈B i := hiS (by simp [S])
    have hyI : y∈B i := hiS (by simp [S])
    have hxJ : x∈B j := hjT (by simp [T])
    have hyJ : y∉B j := by
      intro he
      have hsub : S⊆B j := by simp [S,insert_subset_iff,hxJ,he]
      have hjQ : j∈Q := mem_filter.mpr ⟨mem_univ j,hsub⟩
      exact hjnotU (mem_inter.mpr ⟨hjQ,hjR⟩)
    have hxc : x∈B i∩B j := mem_inter.mpr ⟨hxI,hxJ⟩
    have hyd : y∈B i\B j := mem_sdiff.mpr ⟨hyI,hyJ⟩
    exact ⟨mem_union.mpr (Or.inl (mem_product.mpr ⟨hxc,hyd⟩)),
      mem_union.mpr (Or.inr (mem_product.mpr ⟨hyd,hxc⟩))⟩

theorem actual_B_cross_use_exists (B : Family b) (h : IsCovering B)
    (p : Point×Point) (hp : p∈BCrossResidualPairs B) :
    ∃ uses : Finset (Fin b×Fin b),48≤(∑ q∈uses,positiveBlockWeight B q) ∧
      ∀ q∈uses,p∈orientedUseCandidates B q := by
  classical
  rcases p with ⟨a,c⟩
  let S : Finset Point := {a,c}
  unfold BCrossResidualPairs at hp
  have hpOrd := (mem_filter.mp hp).1
  have hne : a≠c := ordered_pair_distinct_generic (univ : Finset Point) (a,c) hpOrd
  obtain ⟨hS,hd,hpB,hneighbor⟩ := (mem_filter.mp hp).2
  change actualTightProfile B S=[9,7,5,1] at hpB
  have h9 : 9∈actualTightProfile B S := by rw [hpB]; simp
  obtain ⟨z,hzU,hfull⟩ := actual_profile_part_witness B S 9 (by decide) h9
  have hz : z∉S := (mem_sdiff.mp hzU).2
  obtain ⟨w,hw,hsecond,x,hx,hT⟩ := hneighbor
  change (linkSignature B S z).card=13 at hfull
  change (through B S).card=13 at hS
  change w∉S at hw
  change (linkSignature B S w).card=11 at hsecond
  change x∈S at hx
  have hzw : z≠w := by
    intro he
    subst w
    change (linkSignature B S z).card=11 at hsecond
    omega
  have hxAC : x=a ∨ x=c := by simpa [S] using hx
  rcases hxAC with hxa|hxc
  · rw [hxa] at hT
    obtain ⟨uses,hE,hshape⟩ := oriented_B_cross_use_exists B h a c z w hne hz hw hzw hS hT hfull hsecond
    exact ⟨uses,hE,fun q hq=>(hshape q hq).1⟩
  · rw [hxc] at hT
    have he : ({c,a}:Finset Point)=S := by ext u; simp [S,or_comm]
    obtain ⟨uses,hE,hshape⟩ := oriented_B_cross_use_exists B h c a z w (Ne.symm hne)
      (by rw [he]; exact hz) (by rw [he]; exact hw) hzw
      (by rw [he]; exact hS) hT (by rw [he]; exact hfull) (by rw [he]; exact hsecond)
    exact ⟨uses,hE,fun q hq=>(hshape q hq).2⟩

theorem actual_B_positive_edge_capacity (B : Family b) (h : IsCovering B) :
    2*((BCrossResidualPairs B).card:ℤ)≤
      ∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*positiveBlockWeight B q := by
  classical
  let P := BCrossResidualPairs B
  let uses : Point×Point→Finset (Fin b×Fin b) :=
    fun p=>if hp : p∈P then Classical.choose (actual_B_cross_use_exists B h p hp) else ∅
  apply global_positive_edge_residual_bound B h P uses
  · intro p hp
    simp only [uses,dif_pos hp]
    exact (Classical.choose_spec (actual_B_cross_use_exists B h p hp)).1
  · intro p hp q hq
    simp only [uses,dif_pos hp] at hq
    exact (Classical.choose_spec (actual_B_cross_use_exists B h p hp)).2 q hq

theorem actual_B_residual_global (B : Family b) (h : IsCovering B) :
    (∑ p∈orderedPairs (univ : Finset Point),BPositiveEdgeResidual B ({p.1,p.2}:Finset Point))≤
      ∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*positiveBlockWeight B q := by
  classical
  have he : (∑ p∈orderedPairs (univ : Finset Point),BPositiveEdgeResidual B ({p.1,p.2}:Finset Point))=
      2*((BCrossResidualPairs B).card:ℤ) := by
    unfold BPositiveEdgeResidual
    rw [←sum_filter]
    change (∑ _p∈BCrossResidualPairs B,(2:ℤ))=_
    simp [nsmul_eq_mul,mul_comm]
  rw [he]
  exact actual_B_positive_edge_capacity B h

#print axioms actual_B_cross_use_exists
#print axioms actual_B_residual_global
end DotLean001
