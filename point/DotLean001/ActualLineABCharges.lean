import DotLean001.ActualLineCoreExclusion
import DotLean001.ActualLineWitnessRow
import DotLean001.ActualLineCompression
import DotLean001.ActualLineFinalCounts
open Finset
open scoped BigOperators
namespace DotLean001

-- A point charge source must be an actual tight pair, with the other
-- neighboring pair positive.  The third point is therefore unique as a
-- source index for each fixed positive destination.
def ABChargeSource (B : Family b) (a b' y : Point) (k : Nat) : Prop :=
  a≠b' ∧ y≠a ∧ y≠b' ∧
  (((through B ({a,y}:Finset Point)).card=13 ∧ 13<(through B ({b',y}:Finset Point)).card ∧
    (linkSignature B ({a,y}:Finset Point) b').card=k) ∨
   ((through B ({b',y}:Finset Point)).card=13 ∧ 13<(through B ({a,y}:Finset Point)).card ∧
    (linkSignature B ({b',y}:Finset Point) a).card=k))

theorem triple_link_permute (B : Family b) (a b' y : Point) :
    linkSignature B ({a,y}:Finset Point) b'=linkSignature B ({a,b'}:Finset Point) y := by
  unfold linkSignature
  congr 1
  ext z
  simp [or_comm,or_left_comm,or_assoc]

theorem AB_charge_source_high (B : Family b) (a b' y : Point) (k : Nat)
    (hk : ABChargeSource B a b' y k) :
    y∈highSignaturePoints B ({a,b'}:Finset Point) (k-4) := by
  obtain ⟨hab,hya,hyb,hk⟩ := hk
  have he : (linkSignature B ({a,b'}:Finset Point) y).card=k := by
    rcases hk with h|h
    · rw [←triple_link_permute B a b' y]
      exact h.2.2
    · have he := triple_link_permute B b' a y
      have hh : ({b',a}:Finset Point)={a,b'} := by ext z; simp [or_comm]
      rw [hh] at he
      rw [←he]
      exact h.2.2
  simp [highSignaturePoints,signatureExcess,hya,hyb,he] <;> omega

theorem AB_charge_source_excludes_core (B : Family b) (h : IsCovering B)
    (a b' y : Point) (k : Nat) (hk : ABChargeSource B a b' y k)
    (hk11 : 11≤ k) (hk12 : k≤12)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q)
    (hS : ({a,b'}:Finset Point)⊆commonCorePoints B Q)
    (hS15 : (through B ({a,b'}:Finset Point)).card≤15) : False := by
  obtain ⟨hab,hya,hyb,hk⟩ := hk
  rcases hk with hsrc|hsrc
  · exact actual_core_neighbor_charge_excluded B h Q hQ a b' y hab hya.symm hyb.symm
      hS hS15 hsrc.1 (by rw [hsrc.2.2]; exact hk11) (by rw [hsrc.2.2]; exact hk12)
  · have he : ({b',a}:Finset Point)={a,b'} := by ext z; simp [or_comm]
    exact actual_core_neighbor_charge_excluded B h Q hQ b' a y hab.symm hyb.symm hya.symm
      (by rwa [he]) (by rwa [he]) hsrc.1 (by rw [hsrc.2.2]; exact hk11) (by rw [hsrc.2.2]; exact hk12)

theorem AB_charge_sum_bound (B : Family b) (a b' : Point) (A C : Finset Point)
    (hA : ∀ y∈A,ABChargeSource B a b' y 12)
    (hC : ∀ y∈C,ABChargeSource B a b' y 11)
    (chargeA chargeB : Point→ℝ)
    (hca : ∀ y∈A,chargeA y≤8) (hcb : ∀ y∈C,chargeB y≤1) :
    (∑ y∈A,chargeA y)+(∑ y∈C,chargeB y)≤
      8*((highSignaturePoints B ({a,b'}:Finset Point) 8).card:ℝ)+
      ((highSignaturePoints B ({a,b'}:Finset Point) 7).card:ℝ) := by
  have ha : A⊆highSignaturePoints B ({a,b'}:Finset Point) 8 :=
    fun y hy=>AB_charge_source_high B a b' y 12 (hA y hy)
  have hb : C⊆highSignaturePoints B ({a,b'}:Finset Point) 7 :=
    fun y hy=>AB_charge_source_high B a b' y 11 (hC y hy)
  have hac : (A.card:ℝ)≤((highSignaturePoints B ({a,b'}:Finset Point) 8).card:ℝ) := by
    exact_mod_cast card_le_card ha
  have hbc : (C.card:ℝ)≤((highSignaturePoints B ({a,b'}:Finset Point) 7).card:ℝ) := by
    exact_mod_cast card_le_card hb
  have hsA : (∑ y∈A,chargeA y)≤∑ _y∈A,(8:ℝ) := sum_le_sum hca
  have hsB : (∑ y∈C,chargeB y)≤∑ _y∈C,(1:ℝ) := sum_le_sum hcb
  simp [nsmul_eq_mul] at hsA hsB
  linarith

-- If an A source already exhibits a four-point witness, all other A
-- sources through the same excess-one destination use one of its two
-- outside points.  This follows just from the actual incidence counts.
theorem A_source_bound_two (B : Family b) (a b' y z : Point)
    (Q U : Finset (Fin b)) (hQ : Q=through B ({a,y}:Finset Point))
    (hU : U⊆Q) (hUP : U⊆through B ({a,b'}:Finset Point))
    (hcU : U.card=12) (h14 : (through B ({a,b'}:Finset Point)).card=14)
    (hsmall : ∀ v : Point,v∉({a,b',y,z}:Finset Point) → linePointDegree B Q v≤8)
    (A : Finset Point) (hA : ∀ v∈A,ABChargeSource B a b' v 12) : A.card≤2 := by
  have hsub : A⊆({y,z}:Finset Point) := by
    intro v hv
    have hs := AB_charge_source_high B a b' v 12 (hA v hv)
    have hvc : 12≤(linkSignature B ({a,b'}:Finset Point) v).card := by
      have hh := (mem_filter.mp hs).2
      unfold signatureExcess at hh
      omega
    let W := linkSignature B ({a,b'}:Finset Point) v
    have hWsub := signature_subset B ({a,b'}:Finset Point) v
    have hu : (U∪W).card≤14 := by
      have hh := card_le_card (union_subset hUP hWsub)
      change (U∪W).card≤(through B ({a,b'}:Finset Point)).card at hh
      rwa [h14] at hh
    have hcount := card_union_add_card_inter U W
    have hUW : 10≤(U∩W).card := by
      change 12≤ W.card at hvc
      omega
    have hd : (U∩W).card≤ linePointDegree B Q v := by
      apply card_le_card
      intro i hi
      obtain ⟨hiU,hiW⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨hU hiU,(mem_filter.mp hiW).2 (mem_insert_self _ _)⟩
    by_cases hvyz : v∈({y,z}:Finset Point)
    · exact hvyz
    · exfalso
      have hn' : v∉({a,b',y,z}:Finset Point) := by
        obtain ⟨_,hva,hvb,_⟩ := hA v hv
        intro hvall
        simp only [mem_insert,mem_singleton] at hvall
        rcases hvall with ha'|hb'|hy'|hz'
        · exact hva ha'
        · exact hvb hb'
        · exact hvyz (by simp [hy'])
        · exact hvyz (by simp [hz'])
      have hh := hsmall v hn'
      omega
  have hcard := card_le_card hsub
  have hp : ({y,z}:Finset Point).card≤2 := by
    by_cases hyz : y=z <;> simp [hyz]
  exact le_trans hcard hp

#print axioms AB_charge_source_high
#print axioms AB_charge_source_excludes_core
#print axioms AB_charge_sum_bound
#print axioms A_source_bound_two
end DotLean001
