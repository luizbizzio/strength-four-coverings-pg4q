import DotLean003.FinalAllocationCoreFacts
import DotLean003.RegularExcessBridge
import DotLean003.UnitCore

namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
set_option maxHeartbeats 3000000
variable {q : ℕ}

/-- The actual core source subset containing the fixed recipient. -/
def coreSources (B : Spectral.Family q) (u : Finset (Spectral.Pt q)) :
    Finset (Finset (Spectral.Pt q)) :=
  (sources B).filter (fun p =>
    (Allocation.commonPoints B (through B p)).card=q+1 ∧
      u∈Allocation.positivePairs B (through B p) (r q))

def incomingCores (B : Spectral.Family q) (u : Finset (Spectral.Pt q)) :
    Finset (Finset (Spectral.Pt q)) :=
  (coreSources B u).image (through B)

def corePortion (B : Spectral.Family q) (u : Finset (Spectral.Pt q)) : ℝ :=
  ∑ p∈coreSources B u,localDeviation B p/
    ((Allocation.positivePairs B (through B p) (r q)).card:ℝ)

def coreEnvelope (B : Spectral.Family q) (u : Finset (Spectral.Pt q)) : ℝ :=
  ∑ C∈incomingCores B u,Allocation.coreCharge B C (r q) (Spectral.d B)

theorem incoming_core_data (B : Spectral.Family q) (u C : Finset (Spectral.Pt q))
    (hC : C∈incomingCores B u) :
    ∃ p∈sources B,C=through B p ∧ C.card=r q ∧
      (Allocation.commonPoints B C).card=q+1 ∧
      u∈Allocation.positivePairs B C (r q) ∧ 0<Spectral.d B C := by
  obtain ⟨p,hp,hpC⟩ := mem_image.mp hC
  obtain ⟨hpS,hprop⟩ := mem_filter.mp hp
  obtain ⟨_,hcard,hd⟩ := sources_data B p hpS
  refine ⟨p,hpS,hpC.symm,?_,?_,?_,?_⟩ <;> rw [←hpC]
  · exact hcard
  · exact hprop.1
  · exact hprop.2
  · exact hd

theorem incoming_core_subset (B : Spectral.Family q) (u C : Finset (Spectral.Pt q))
    (hC : C∈incomingCores B u) : C⊆through B u := by
  obtain ⟨p,hp,hpC,hcard,hcommon,hu,hd⟩ := incoming_core_data B u C hC
  exact Allocation.common_label_subset B C (mem_powersetCard.mp (mem_filter.mp hu).1).1

/-- Group by the actual label-set identity. Each core contributes no more
than its complete equal-share amount, without treating different generating
tight pairs as different cores. -/
theorem core_portion_le_envelope (B : Spectral.Family q) (u : Finset (Spectral.Pt q)) :
    corePortion B u≤coreEnvelope B u := by
  classical
  let K := incomingCores B u
  let S := coreSources B u
  let f (p : Finset (Spectral.Pt q)) := localDeviation B p/
    ((Allocation.positivePairs B (through B p) (r q)).card:ℝ)
  have he : (∑ p∈S,f p) =
      ∑ p∈S,∑ C∈K,if through B p=C then f p else 0 := by
    apply sum_congr rfl
    intro p hp
    have hm : through B p∈K := mem_image.mpr ⟨p,hp,rfl⟩
    symm
    rw [←sum_filter]
    have hf : K.filter (fun C=>through B p=C)={through B p} := by
      ext C
      simp only [mem_filter,mem_singleton]
      constructor
      · exact fun h=>h.2.symm
      · intro h
        subst C
        exact ⟨hm,rfl⟩
    rw [hf,sum_singleton]
  change (∑ p∈S,f p)≤∑ C∈K,Allocation.coreCharge B C (r q) (Spectral.d B)
  rw [he,sum_comm]
  apply sum_le_sum
  intro C hC
  obtain ⟨p,hp,hpC,hcard,hcommon,hu,hd⟩ := incoming_core_data B u C hC
  let F := S.filter (fun p=>through B p=C)
  have hF : F⊆Allocation.tightPairs B C (r q) := by
    intro t ht
    obtain ⟨htS,htC⟩ := mem_filter.mp ht
    have htSource := (mem_filter.mp htS).1
    obtain ⟨htcard,httight,_⟩ := sources_data B t htSource
    have hsub := Allocation.common_contains_generator B t
    rw [show Allocation.labelSet B t=through B t from rfl,htC] at hsub
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub,htcard⟩,httight⟩
  have hsum : (∑ t∈S,if through B t=C then f t else 0)=
      ∑ t∈F,Spectral.d B C/((Allocation.positivePairs B C (r q)).card:ℝ) := by
    rw [←sum_filter]
    apply sum_congr rfl
    intro t ht
    dsimp [f,localDeviation]
    rw [(mem_filter.mp ht).2]
  rw [hsum]
  have hnon : 0≤Spectral.d B C/((Allocation.positivePairs B C (r q)).card:ℝ) :=
    div_nonneg hd.le (by positivity)
  have hb := sum_le_sum_of_subset_of_nonneg hF (fun _ _ _=>hnon)
  calc
    _ ≤ ∑ _t∈Allocation.tightPairs B C (r q),
      Spectral.d B C/((Allocation.positivePairs B C (r q)).card:ℝ) := hb
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,Allocation.coreCharge]
      ring

/-- All actual core facts, including the outside tail when a core was
selected on the basis of its common-set cardinality rather than zero
omissions of an arbitrary selected set. -/
theorem incoming_core_geometry (hq : 4≤q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (u C : Finset (Spectral.Pt q)) (hC : C∈incomingCores B u) :
    Spectral.d B C≤(r q:ℝ) ∧
    (∀ z∉Allocation.commonPoints B C,q+1≤(C.filter (fun i=>z∈B i)).card) ∧
    (∑ z∈univ\Allocation.commonPoints B C,
      ((C.filter (fun i=>z∈B i)).card-(q+1)))=q+1 ∧
    ∀ z∉Allocation.commonPoints B C,(C.filter (fun i=>z∈B i)).card≤2*q+1 := by
  obtain ⟨p,hp,hpC,hcard,hcommon,hu,hd⟩ := incoming_core_data B u C hC
  have hc : (Allocation.commonPoints B (through B p)).card=q+1 := by
    rwa [←hpC]
  obtain ⟨hD,hlo,hhi,htail⟩ := source_core_facts hq B hB cover p hp hc
  unfold localDeviation at hD
  rw [←hpC] at hD hlo hhi htail
  refine ⟨hD,hlo,htail,?_⟩
  intro z hz
  have hh := hhi z hz
  omega

/-- A core is counted once and charged at most its exact share. -/
theorem incoming_core_charge_lt (hq : 4≤q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (u C : Finset (Spectral.Pt q)) (hC : C∈incomingCores B u) :
    Allocation.coreCharge B C (r q) (Spectral.d B)<(r q:ℝ)^2/2 := by
  obtain ⟨p,hp,hpC,hcard,hcommon,hu,hd⟩ := incoming_core_data B u C hC
  obtain ⟨hD,_,_,_⟩ := incoming_core_geometry hq B hB cover u C hC
  have hcPos : 0<(Allocation.positivePairs B C (r q)).card := card_pos.mpr ⟨u,hu⟩
  have hr : (r q:ℝ)=Allocation.rad q := by simp [r,Allocation.rad]
  have hb := Allocation.core_charge_lt B C (r q) q hq hcard hr hcommon
    (Spectral.d B) hd.le hD hcPos
  simpa [←hr] using hb

theorem incoming_core_overlap (hq : 4≤q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (u C D : Finset (Spectral.Pt q)) (hC : C∈incomingCores B u)
    (hD : D∈incomingCores B u) (hne : C≠D) : (C∩D).card≤2*q+1 := by
  obtain ⟨p,hp,hpC,hCC,hSC,_,_⟩ := incoming_core_data B u C hC
  obtain ⟨p',hp',hpD,hDD,hSD,_,_⟩ := incoming_core_data B u D hD
  obtain ⟨_,_,_,hout⟩ := incoming_core_geometry hq B hB cover u D hD
  exact Allocation.distinct_core_overlap B C D p hpC (hCC.trans hDD.symm)
    hne (hSC.trans hSD.symm) (2*q+1) hout

/-- At most eight cores can contain a positive recipient. Two distinct
cores already require excess twelve. -/
theorem incoming_core_counts (hq : 4≤q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (u : Finset (Spectral.Pt q)) (hu : u∈positive B) :
    (incomingCores B u).card≤8 ∧
      (2≤(incomingCores B u).card→12≤pairExcess B u) := by
  have huc : u.card=2 := (mem_powersetCard.mp (mem_filter.mp hu).1).2
  have hup := (mem_filter.mp hu).2
  have hUcard : (through B u).card=r q+pairExcess B u := by unfold pairExcess; omega
  have hf := pairExcess_le_r hq B cover u huc
  let K := incomingCores B u
  have hUsize : ((through B u).card:ℝ)≤2*(r q:ℝ) := by
    exact_mod_cast (show (through B u).card≤2*r q by omega)
  have hR : 0<(r q:ℝ) := by exact_mod_cast r_pos q
  have hL : 7*((2*q+1:ℕ):ℝ)≤3*(r q:ℝ) := by
    have h := Allocation.overlap_cap_ratio (q:=(q:ℝ)) (by exact_mod_cast hq)
    simpa [r,Allocation.rad,Allocation.overlapCap] using h
  have hcount : K.card≤8 := by
    apply Allocation.at_most_eight_cores (fun C : Finset (Spectral.Pt q)=>C) (through B u)
      K (fun C hC=>incoming_core_subset B u C hC) (r q:ℝ) ((2*q+1:ℕ):ℝ) hR hUsize
    · intro C hC
      obtain ⟨_,_,_,hc,_,_,_⟩ := incoming_core_data B u C hC
      exact_mod_cast hc
    · intro C hC D hD hne
      exact_mod_cast incoming_core_overlap hq B hB cover u C D hC hD hne
    · exact hL
  refine ⟨hcount,?_⟩
  intro htwo
  change 2 ≤ K.card at htwo
  obtain ⟨C,hC,D,hD,hne⟩ := one_lt_card.mp (show 1 < K.card by omega)
  obtain ⟨_,_,_,hCC,_,_,_⟩ := incoming_core_data B u C hC
  obtain ⟨_,_,_,hDD,_,_,_⟩ := incoming_core_data B u D hD
  have hh := Allocation.two_core_union_excess C D (through B u) (r q)
    (pairExcess B u) (2*q+1) hCC hDD hUcard
    (incoming_core_subset B u C hC) (incoming_core_subset B u D hD)
    (incoming_core_overlap hq B hB cover u C D hC hD hne)
  unfold r at hh
  have hp := Nat.mul_le_mul (show 4≤q by omega) (show 3≤q-1 by omega)
  have hqeq : q*(q-1)+q=q*q := by
    calc
      q*(q-1)+q = q*(q-1)+q*1 := by simp
      _ = q*((q-1)+1) := by rw [Nat.mul_add]
      _ = q*q := by rw [show q-1+1=q by omega]
  rw [pow_two] at hh
  omega

end
end DotLean003.FinalAllocation
