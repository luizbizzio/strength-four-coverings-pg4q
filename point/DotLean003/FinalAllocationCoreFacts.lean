import DotLean003.FinalAllocationMass
namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
variable {q : ℕ}

/-- The source route classifies a core by its exact common-point cardinality.
This lemma derives the recovered-line deviation allowance, tail bound and
outside-point multiplicities from that classification and actual coverage. -/
theorem source_core_facts (hq : 4≤q) (B : Spectral.Family q) (h : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (p : Finset (Spectral.Pt q)) (hp : p∈sources B)
    (hC : (Allocation.commonPoints B (through B p)).card=q+1) :
    localDeviation B p≤(r q:ℝ) ∧
    (∀ z∉Allocation.commonPoints B (through B p),
      q+1≤((through B p).filter (fun i=>z∈B i)).card) ∧
    (∀ z∉Allocation.commonPoints B (through B p),
      ((through B p).filter (fun i=>z∈B i)).card≤2*(q+1)-1) ∧
    (∑ z∈univ\Allocation.commonPoints B (through B p),
      (((through B p).filter (fun i=>z∈B i)).card-(q+1)))=q+1 := by
  classical
  obtain ⟨hpc,ht,hd⟩ := sources_data B p hp
  let C := through B p
  let S := Allocation.commonPoints B C
  let T := S\p
  have hpS : p⊆S := Allocation.common_contains_generator B p
  have hTc : T.card=q-1 := by
    unfold T S C
    rw [card_sdiff hpS,hC,hpc]
    omega
  have hTO : T⊆univ\p := by
    intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩
  have hS : S=p∪T := by
    ext z
    constructor
    · intro hz
      by_cases hpz : z∈p
      · exact mem_union.mpr (Or.inl hpz)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hz,hpz⟩))
    · intro hz
      rcases mem_union.mp hz with hz|hz
      · exact hpS hz
      · exact (mem_sdiff.mp hz).1
  have htC : C.card=r q := ht
  have hfull (z : Spectral.Pt q) (hz : z∈T) : Signed.linkSignature B p z=C := by
    unfold Signed.linkSignature
    apply le_antisymm
    · exact through_mono B (subset_insert z p)
    · intro i hi
      have hzS := (mem_sdiff.mp hz).1
      have hzFull : z∈Signed.lineFullPoints B C := by
        rw [Signed.fullPoints_eq_common]
        exact hzS
      have hzi : z∈B i := (Signed.fullPoints_iff B C z).mp hzFull i hi
      exact mem_filter.mpr ⟨mem_univ _,insert_subset_iff.mpr ⟨hzi,(mem_filter.mp hi).2⟩⟩
  have hmin := triple_signature_min hq B cover p hpc
  let g (z : Spectral.Pt q) : ℤ := ((Signed.linkSignature B p z).card:ℤ)-((q:ℤ)+1)
  have hgT : ∑ z∈T,g z = ((q:ℤ)-1)*(q:ℤ)^2 := by
    calc
      _ = ∑ _z∈T,(q:ℤ)^2 := by
        apply sum_congr rfl
        intro z hz
        unfold g
        rw [hfull z hz,htC]
        unfold r
        push_cast
        ring
      _ = _ := by
        simp [hTc,nsmul_eq_mul,Nat.cast_sub (by omega : 1≤q)]
  have hsum := Signed.tight_link_excess_sum hq B h p hpc ht
  change (∑ z∈univ\p,g z)=_ at hsum
  have hsplit := sum_sdiff (f:=g) hTO
  have htailZ : ∑ z∈(univ\p)\T,g z=(q:ℤ)+1 := by
    rw [hsum,hgT] at hsplit
    linarith
  have htailN : (∑ z∈(univ\p)\T,((Signed.linkSignature B p z).card-(q+1)))=q+1 := by
    have hc : ((∑ z∈(univ\p)\T,((Signed.linkSignature B p z).card-(q+1)) : ℕ):ℤ)
        = ∑ z∈(univ\p)\T,g z := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro z hz
      rw [Nat.cast_sub (hmin z (mem_sdiff.mp hz).1)]
      simp [g]
    rw [htailZ] at hc
    exact_mod_cast hc
  have hX0 : ∑ z∈T,(r q-(Signed.linkSignature B p z).card)=0 := by
    apply sum_eq_zero
    intro z hz
    rw [hfull z hz,ht,Nat.sub_self]
  have hdZ : 0≤Signed.orderedLinkDeviation B p := by
    have hh := Signed.ordered_link_deviation_real B p
    change 0<Spectral.d B (through B p) at hd
    exact_mod_cast (show (0:ℝ)≤(Signed.orderedLinkDeviation B p:ℝ) by linarith)
  obtain ⟨plane,_,hmeet⟩ := Signed.actual_plane_recovery hq B h cover p hpc ht hdZ hmin
  have hdB := Signed.actual_link_plane_bound hq B h p plane hmeet
  have hdR : (Signed.orderedLinkDeviation B p:ℝ)≤2*(r q:ℝ) := by exact_mod_cast hdB
  rw [Signed.ordered_link_deviation_real] at hdR
  have hdo := (Signed.actual_core_common_from_cover hq B h cover p T hpc ht hdZ hmin hTO hTc
    hX0 htailN).2.2
  have hOut : (univ\p)\T = univ\S := by rw [hS]; ext z; simp <;> tauto
  have hZeq (z : Spectral.Pt q) :
      ((through B p).filter (fun i=>z∈B i)).card=(Signed.linkSignature B p z).card := by
    exact Signed.through_degree_as_signature B p z
  refine ⟨by unfold localDeviation; linarith,?_,?_,?_⟩
  · intro z hz
    rw [hZeq]
    exact hmin z (mem_sdiff.mpr ⟨mem_univ _,fun hpz=>hz (hpS hpz)⟩)
  · exact hdo
  · rw [hOut] at htailN
    simp_rw [hZeq]
    exact htailN

#print axioms source_core_facts
end
end DotLean003.FinalAllocation
