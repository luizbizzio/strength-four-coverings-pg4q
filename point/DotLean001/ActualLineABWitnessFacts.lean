import DotLean001.ActualLineCapacityCompose
import DotLean001.ActualSpecialProfiles
import DotLean001.ActualChargeMatrix
open Finset
open scoped BigOperators
namespace DotLean001

theorem type_A_profile_support (p : List Nat) (hp : p∈typeAProfiles) :
    p.count 9=1 ∧ p.count 8=1 ∧ (∀ k∈p,k=9 ∨ k=8 ∨ k≤4) ∧ 9∈p := by
  have hh : ∀ p∈typeAProfiles,p.count 9=1 ∧ p.count 8=1 ∧
      (∀ k∈p,k=9 ∨ k=8 ∨ k≤4) ∧ 9∈p := by decide
  exact hh p hp

theorem AB_target_card_A (B : Family b) (T : Finset Point) (ht : T.card=2)
    (hp : actualTightProfile B T∈typeAProfiles) : (ABTargets B T 12).card=2 := by
  have hc := target_witness_card B T 8 (by decide)
  rw [(type_A_profile_support _ hp).2.1] at hc
  exact (AB_targets_two B T 12 ht hc).1

theorem AB_target_card_B (B : Family b) (T : Finset Point) (ht : T.card=2)
    (hp : actualTightProfile B T=[9,7,5,1]) : (ABTargets B T 11).card=2 := by
  have hc := target_witness_card B T 7 (by decide)
  rw [hp] at hc
  norm_num at hc
  exact (AB_targets_two B T 11 ht hc).1

theorem profile_A_four_outside_small (B : Family b) (T : Finset Point)
    (hp : actualTightProfile B T∈typeAProfiles)
    (w z : Point) (hw : w∉T) (hz : z∉T)
    (hw12 : (linkSignature B T w).card=12) (hz13 : (linkSignature B T z).card=13)
    (v : Point) (hv : v∉insert w (insert z T)) :
    linePointDegree B (through B T) v≤8 := by
  have hvT : v∉T := fun h=>hv (by simp [h])
  have hvw : v≠w := fun e=>hv (by simp [e])
  have hvz : v≠z := fun e=>hv (by simp [e])
  have hnum := type_A_profile_support _ hp
  have hdegree := line_degree_as_signature_intersection B T (through B T) (Subset.refl _) v
  rw [inter_eq_right.mpr (signature_subset B T v)] at hdegree
  rw [hdegree]
  by_contra! hn
  have hpos : v∈positiveSignaturePoints B T := by
    simp [positiveSignaturePoints,signatureExcess,hvT]
    omega
  have hmem := (actual_profile_excess_mem B T (signatureExcess B T v)).2 ⟨v,hpos,rfl⟩
  have hh := hnum.2.2.1 _ hmem
  have hsg : 4<signatureExcess B T v := by unfold signatureExcess; omega
  rcases hh with h9|h8|h4
  · have hc := actual_profile_count_size B T 9 (by decide)
    rw [hnum.1] at hc
    have hv13 : (linkSignature B T v).card=13 := by unfold signatureExcess at h9; omega
    have he : ({v,z}:Finset Point)⊆(univ\T).filter (fun x=>(linkSignature B T x).card=4+9) := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [hvT,hv13,hz,hz13]
    have hcard := card_le_card he
    simp [hvz,←hc] at hcard
  · have hc := actual_profile_count_size B T 8 (by decide)
    rw [hnum.2.1] at hc
    have hv12 : (linkSignature B T v).card=12 := by unfold signatureExcess at h8; omega
    have he : ({v,w}:Finset Point)⊆(univ\T).filter (fun x=>(linkSignature B T x).card=4+8) := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [hvT,hv12,hw,hw12]
    have hcard := card_le_card he
    simp [hvw,←hc] at hcard
  · omega

theorem actual_AB_witness_compression_A (B : Family 120) (h : IsCovering B)
    (a b' y : Point) (hab : a≠b') (hay : a≠y) (hby : b'≠y)
    (h14 : (through B ({a,b'}:Finset Point)).card=14)
    (ht : (through B ({a,y}:Finset Point)).card=13)
    (hA : actualTightProfile B ({a,y}:Finset Point)∈typeAProfiles)
    (h12 : (linkSignature B ({a,y}:Finset Point) b').card=12)
    (A : Finset Point) (hAs : ∀ v∈A,ABChargeSource B a b' v 12) :
    A.card≤2 ∧ orderedLinkDeviation B ({a,b'}:Finset Point)<156 := by
  let T : Finset Point := {a,y}
  let P : Finset Point := {a,b'}
  have ht2 : T.card=2 := by simp [T,hay]
  have hwp : b'∉T := by simp [T,hab.symm,hby]
  obtain ⟨z,hz,h13⟩ := actual_profile_part_witness B T 9 (by decide)
    (type_A_profile_support _ hA).2.2.2
  have hzT := (mem_sdiff.mp hz).2
  let U := linkSignature B T b'
  let V := through B P\U
  have hUP : U⊆through B P := by
    rw [show U=linkSignature B P y from triple_link_permute B a b' y]
    exact signature_subset B P y
  have hUQ : U⊆through B T := signature_subset B T b'
  have hcU : U.card=12 := h12
  have hcV : V.card=2 := by
    change ((through B P)\U).card=2
    rw [card_sdiff hUP,h14,hcU]
  have hUV : Disjoint U V := by
    rw [disjoint_left]
    intro i hi hv
    exact (mem_sdiff.mp hv).2 hi
  have hu : U∪V=through B P := by
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with hu|hv
      · exact hUP hu
      · exact (mem_sdiff.mp hv).1
    · intro hi
      by_cases hU : i∈U
      · exact mem_union.mpr (Or.inl hU)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hi,hU⟩))
  have hsmall : ∀ v : Point,v∉({a,b',y,z}:Finset Point)→ linePointDegree B (through B T) v≤8 := by
    intro v hv
    apply profile_A_four_outside_small B T hA b' z hwp hzT h12 h13 v
    simpa [T,or_assoc,or_left_comm,or_comm] using hv
  have hnum : orderedLinkDeviation B T≤16 := by
    have hd := actual_profile_moment_exact B h T ht2 ht
    have hh : ∀ p∈typeAProfiles,(Int.ofNat ((p.map (fun g : Nat => (g*g : Nat))).sum))-146≤16 := by decide
    rw [hd]
    exact hh _ hA
  have hsub := actual_type_A_subdeviation B h T ht2 ht z hzT h13 hnum U hUQ hcU
  exact ⟨A_source_bound_two B a b' y z _ U rfl hUQ hUP hcU h14 hsmall A hAs,
    actual_compression_A B h P U V hUV hu hcU hcV hsub⟩

theorem actual_AB_witness_compression_B (B : Family 120) (h : IsCovering B)
    (a b' y : Point) (hab : a≠b') (hay : a≠y) (hby : b'≠y)
    (h14 : (through B ({a,b'}:Finset Point)).card=14)
    (ht : (through B ({a,y}:Finset Point)).card=13)
    (hB : actualTightProfile B ({a,y}:Finset Point)=[9,7,5,1])
    (h11 : (linkSignature B ({a,y}:Finset Point) b').card=11)
    (hmax : ∀ q∈orderedPairs (through B ({a,y}:Finset Point)),orderedBlockDev B q≤1) :
    orderedLinkDeviation B ({a,b'}:Finset Point)<176 := by
  let T : Finset Point := {a,y}
  let P : Finset Point := {a,b'}
  have ht2 : T.card=2 := by simp [T,hay]
  obtain ⟨z,hz,h13⟩ := actual_profile_part_witness B T 9 (by decide) (by simp [T,hB])
  have hzT := (mem_sdiff.mp hz).2
  let U := linkSignature B T b'
  let V := through B P\U
  have hUP : U⊆through B P := by
    rw [show U=linkSignature B P y from triple_link_permute B a b' y]
    exact signature_subset B P y
  have hUQ : U⊆through B T := signature_subset B T b'
  have hcU : U.card=11 := h11
  have hcV : V.card=3 := by
    change ((through B P)\U).card=3
    rw [card_sdiff hUP,h14,hcU]
  have hUV : Disjoint U V := by
    rw [disjoint_left]
    intro i hi hv
    exact (mem_sdiff.mp hv).2 hi
  have hu : U∪V=through B P := by
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with hu|hv
      · exact hUP hu
      · exact (mem_sdiff.mp hv).1
    · intro hi
      by_cases hU : i∈U
      · exact mem_union.mpr (Or.inl hU)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hi,hU⟩))
  have hnum : orderedLinkDeviation B T≤10 := by
    have hd := actual_profile_moment_exact B h T ht2 ht
    rw [hB] at hd
    norm_num at hd
    omega
  have hsub := actual_type_B_subdeviation B h T ht2 ht z hzT h13 hnum hmax U hUQ hcU
  exact actual_compression_B B h P U V hUV hu hcU hcV hsub

#print axioms actual_AB_witness_compression_A
#print axioms actual_AB_witness_compression_B
end DotLean001
