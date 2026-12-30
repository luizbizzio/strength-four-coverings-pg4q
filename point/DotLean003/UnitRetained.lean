import DotLean003.UnitWitness
import DotLean003.UnitCapacity

/-! The actual retained-label table and the unit-excess noncore recipient
bound, connected to the exact source pair and indexed covering. -/

namespace DotLean003
namespace Compression
open Finset
open scoped BigOperators
open DotLean002
set_option maxHeartbeats 2000000

variable {q : ℕ}

/-- The retained signed value from the full-signature count, removed row
sum, and internal removed pairs. Here m is the upper bound on the number
of selected incomplete signatures. -/
theorem retained_from_full_count (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (S F W : Finset (Spectral.Pt q)) (hS : S.card=2)
    (hI : (through B S).card=r q)
    (hF : F ⊆ univ\S)
    (hfull : ∀ z ∈ F,(through B (insert z S)).card=r q)
    (hW : W ⊆ through B S) (h m : ℕ) (hWcard : W.card=h)
    (hFc : q ≤ F.card+m+1) (D K : ℝ)
    (hdI : Spectral.d B (through B S) ≤ D) (hdW : Spectral.d B W ≤ K) :
    Spectral.d B ((through B S)\W) ≤ D+(h:ℝ)*(m:ℝ)*(q:ℝ)^2+K := by
  have hFcR : (q:ℝ) ≤ (F.card:ℝ)+(m:ℝ)+1 := by exact_mod_cast hFc
  have hrho (i : Spectral.Pt q) (hi : i ∈ W) :
      -(m:ℝ)*(q:ℝ)^2 ≤ ∑ j ∈ through B S,Spectral.Delta B i j := by
    have hh := row_deviation_full_points_lower hq B hB cover S F hS hI hF hfull i (hW hi)
    have hp := mul_le_mul_of_nonneg_right hFcR (sq_nonneg (q:ℝ))
    nlinarith only [hh,hp]
  have hrows : ∑ _i ∈ W,(-(m:ℝ)*(q:ℝ)^2) ≤ 
      ∑ i ∈ W,∑ j ∈ through B S,Spectral.Delta B i j := sum_le_sum hrho
  simp only [sum_const,nsmul_eq_mul,hWcard] at hrows
  have he := retained_deviation_identity B (through B S) W hW
  nlinarith only [he,hrows,hdI,hdW]

theorem retained_one_removed_zero (B : Spectral.Family q)
    {W : Finset (Spectral.Pt q)} (hW : W.card=1) : Spectral.d B W=0 := by
  obtain ⟨i,he⟩ := card_eq_one.mp hW
  rw [he]
  exact singleton_deviation_zero B i

/-- The complete retained table from the real covering, selected omission
vector, and the source polynomial bound. No finite lookup table is assumed. -/
theorem retained_table (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (S T W : Finset (Spectral.Pt q)) (w : Spectral.Pt q)
    (hS : S.card=2) (hI : (through B S).card=r q)
    (hT : T ⊆ univ\S) (hTc : T.card=q-1)
    (hW : W ⊆ through B S) (h X : ℕ) (hh : 0 < h) (hWc : W.card=h)
    (hw : w ∈ T)
    (hwMiss : r q-(through B (insert w S)).card=h)
    (hX : (∑ z ∈ T,(r q-(through B (insert z S)).card))=X)
    (hmin : ∀ z ∈ T,0 < r q-(through B (insert z S)).card → 
      h ≤ r q-(through B (insert z S)).card)
    (h4 : q=4 → X ≤ 3) (h5 : q=5 → X ≤ 2) (h6 : 6 ≤ q → X ≤ 1)
    (h3 : X=3 → ∃ z ∈ T,r q-(through B (insert z S)).card=3)
    (hsrc : Spectral.d B (through B S) ≤ Allocation.poly (q:ℝ) (X:ℝ)) :
    h ≤ X ∧ X ≤ 3 ∧
    (q=4 → h=1 → Spectral.d B ((through B S)\W) ≤ 47) ∧
    (q=4 → h=2 → Spectral.d B ((through B S)\W) ≤ 60) ∧
    (q=4 → h=3 → Spectral.d B ((through B S)\W) ≤ 161/2) ∧
    (q=5 → h=1 → Spectral.d B ((through B S)\W) ≤ 68) ∧
    (q=5 → h=2 → Spectral.d B ((through B S)\W) ≤ 83) ∧
    (6 ≤ q → h=1 ∧ Spectral.d B ((through B S)\W) ≤ (q:ℝ)^2+3*((q:ℝ)+1)) := by
  let miss (z : Spectral.Pt q) := r q-(through B (insert z S)).card
  let F := T.filter (fun z=>miss z=0)
  obtain ⟨hHX,hX3,hX2,hXeq,hFone,hFtwo,hFlarge⟩ :=
    full_signature_counts T miss q X h hq hTc hX w hw hwMiss hh hmin h4 h5 h6 h3
  have hF : F ⊆ univ\S := (filter_subset _ _).trans hT
  have hfull (z : Spectral.Pt q) (hz : z ∈ F) :
      (through B (insert z S)).card=r q := by
    have hzero := (mem_filter.mp hz).2
    have hle := card_le_card (through_mono B (subset_insert z S))
    rw [hI] at hle
    change r q-(through B (insert z S)).card=0 at hzero
    omega
  have hsrc1 : h=1 → Spectral.d B (through B S) ≤ 3*Allocation.ell (q:ℝ) := by
    intro he
    have hXX : X=1∨X=2 := by have h := hX2 he; omega
    have hXXR : (X:ℝ)=1∨(X:ℝ)=2 := by
      rcases hXX with h|h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    exact Allocation.source_h1_bound (by exact_mod_cast hq) hXXR hsrc
  have hW0 : h=1 → Spectral.d B W ≤ 0 := fun he=>
    le_of_eq (retained_one_removed_zero B (by omega))
  have hWs : Spectral.d B W ≤ (r q:ℝ)*(h:ℝ)/2 := by
    have hm := Spectral.deviation_le hq B hB W
    rwa [hWc] at hm
  refine ⟨hHX,hX3,?_,?_,?_,?_,?_,?_⟩
  · intro he heh
    have h := retained_from_full_count hq B hB cover S F W hS hI hF hfull hW h 2
      hWc (hFone heh) (3*Allocation.ell (q:ℝ)) 0 (hsrc1 heh) (hW0 heh)
    exact h.trans (by rw [he,heh]; norm_num [Allocation.ell])
  · intro he heh
    have heX : X=2 := by have hh2 := hXeq (by omega : 2 ≤ h); omega
    have hd : Spectral.d B (through B S) ≤ 7 :=
      hsrc.trans (by rw [he,heX]; norm_num [Allocation.poly,Allocation.ell])
    have hw21 : Spectral.d B W ≤ 21 :=
      hWs.trans (by rw [he,heh]; norm_num [r])
    have h := retained_from_full_count hq B hB cover S F W hS hI hF hfull hW h 1
      hWc (hFtwo (by omega)) 7 21 hd hw21
    exact h.trans (by rw [he,heh]; norm_num)
  · intro he heh
    have heX : X=3 := by have hh2 := hXeq (by omega : 2 ≤ h); omega
    have hd : Spectral.d B (through B S) ≤ 1 :=
      hsrc.trans (by rw [he,heX]; norm_num [Allocation.poly,Allocation.ell])
    have hw315 : Spectral.d B W ≤ 63/2 :=
      hWs.trans (by rw [he,heh]; norm_num [r])
    have h := retained_from_full_count hq B hB cover S F W hS hI hF hfull hW h 1
      hWc (hFtwo (by omega)) 1 (63/2) hd hw315
    exact h.trans (by rw [he,heh]; norm_num)
  · intro he heh
    have h := retained_from_full_count hq B hB cover S F W hS hI hF hfull hW h 2
      hWc (hFone heh) (3*Allocation.ell (q:ℝ)) 0 (hsrc1 heh) (hW0 heh)
    exact h.trans (by rw [he,heh]; norm_num [Allocation.ell])
  · intro he heh
    have heX : X=2 := by have hh2 := hXeq (by omega : 2 ≤ h); omega
    have hd : Spectral.d B (through B S) ≤ 2 :=
      hsrc.trans (by rw [he,heX]; norm_num [Allocation.poly,Allocation.ell])
    have hw31 : Spectral.d B W ≤ 31 :=
      hWs.trans (by rw [he,heh]; norm_num [r])
    have h := retained_from_full_count hq B hB cover S F W hS hI hF hfull hW h 1
      hWc (hFtwo (by omega)) 2 31 hd hw31
    exact h.trans (by rw [he,heh]; norm_num)
  · intro hq6
    obtain ⟨he,_,hc⟩ := hFlarge hq6
    refine ⟨he,?_⟩
    have h := retained_from_full_count hq B hB cover S F W hS hI hF hfull hW h 1
      hWc hc (3*Allocation.ell (q:ℝ)) 0 (hsrc1 he) (hW0 he)
    exact h.trans (by rw [he]; norm_num [Allocation.ell] <;> ring_nf <;> linarith)

/-- Finish the noncore charge branch once the actual minimum-omission
witness has fixed the removed/retained label sets and its verified
omission concentration data. The total charge is bounded separately
by the confined witness count. -/
theorem noncore_unit_capacity (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (S T W P : Finset (Spectral.Pt q)) (w : Spectral.Pt q)
    (hS : S.card=2) (hI : (through B S).card=r q)
    (hT : T ⊆ univ\S) (hTc : T.card=q-1)
    (hW : W ⊆ through B S) (h X : ℕ) (hh : 0 < h) (hWc : W.card=h)
    (hw : w ∈ T)
    (hwMiss : r q-(through B (insert w S)).card=h)
    (hX : (∑ z ∈ T,(r q-(through B (insert z S)).card))=X)
    (hmin : ∀ z ∈ T,0 < r q-(through B (insert z S)).card → 
      h ≤ r q-(through B (insert z S)).card)
    (h4 : q=4 → X ≤ 3) (h5 : q=5 → X ≤ 2) (h6 : 6 ≤ q → X ≤ 1)
    (h3 : X=3 → ∃ z ∈ T,r q-(through B (insert z S)).card=3)
    (hsrc : Spectral.d B (through B S) ≤ Allocation.poly (q:ℝ) (X:ℝ))
    (hP : P.card=r q+1) (hUP : ((through B S)\W) ⊆ P)
    (j : ℝ) (hj : j ≤ ((q:ℝ)-1)*sourceCap q h/2) :
    Spectral.d B P+j < (r q:ℝ)*((r q:ℝ)+1)/2 := by
  obtain ⟨hHX,hX3,h41,h42,h43,h51,h52,hbig⟩ := retained_table hq B hB cover
    S T W w hS hI hT hTc hW h X hh hWc hw hwMiss hX hmin h4 h5 h6 h3 hsrc
  let U := (through B S)\W
  let V := P\U
  have hUCount : U.card+h=r q := by
    dsimp [U]
    rw [card_sdiff hW,hI,hWc]
    have hc := card_le_card hW
    rw [hI,hWc] at hc
    omega
  have hVCount : V.card=h+1 := by
    dsimp [V]
    rw [card_sdiff hUP,hP]
    change r q + 1 - U.card = h + 1
    omega
  have hUV : Disjoint U V := by
    apply disjoint_left.mpr
    intro i hiU hiV
    exact (mem_sdiff.mp hiV).2 hiU
  have hUnion : U∪V=P := by
    ext i
    simp only [V,mem_union,mem_sdiff]
    constructor
    · rintro (h|h)
      · exact hUP h
      · exact h.1
    · intro hi
      by_cases hu : i ∈ U
      · exact Or.inl hu
      · exact Or.inr ⟨hi,hu⟩
  change Spectral.d B P+j < _
  rw [←hUnion]
  by_cases he4 : q=4
  · have hh4 : h=1∨h=2∨h=3 := by omega
    subst q
    norm_num [r] at hUCount ⊢
    rcases hh4 with heh|heh|heh
    · have hJ := hj
      rw [heh] at hJ
      norm_num [sourceCap] at hJ
      exact covering_capacity_q4h1 B hB U V hUV (by omega) (by omega) (h41 rfl heh) j hJ
    · have hJ := hj
      rw [heh] at hJ
      norm_num [sourceCap] at hJ
      exact covering_capacity_q4h2 B hB U V hUV (by omega) (by omega) (h42 rfl heh) j hJ
    · have hJ := hj
      rw [heh] at hJ
      norm_num [sourceCap] at hJ
      exact covering_capacity_q4h3 B hB U V hUV (by omega) (by omega) (h43 rfl heh) j hJ
  by_cases he5 : q=5
  · have hX2 := h5 he5
    have hh5 : h=1∨h=2 := by omega
    subst q
    norm_num [r] at hUCount ⊢
    rcases hh5 with heh|heh
    · have hJ := hj
      rw [heh] at hJ
      norm_num [sourceCap] at hJ
      exact covering_capacity_q5h1 B hB U V hUV (by omega) (by omega) (h51 rfl heh) j hJ
    · have hJ := hj
      rw [heh] at hJ
      norm_num [sourceCap] at hJ
      exact covering_capacity_q5h2 B hB U V hUV (by omega) (by omega) (h52 rfl heh) j hJ
  · have hq6 : 6 ≤ q := by omega
    obtain ⟨heh,hd⟩ := hbig hq6
    have hJ := hj
    rw [heh] at hJ
    simp [sourceCap] at hJ
    exact covering_capacity_q_ge6 hq6 B hB U V hUV (by omega) (by omega) hd j
      (by nlinarith only [hJ])

#print axioms retained_table
#print axioms noncore_unit_capacity
end Compression
end DotLean003
