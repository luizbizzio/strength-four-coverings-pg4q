import DotLean003.RetainedRows
import DotLean003.SignedConcentrationActual
import DotLean003.SignedCoreFacts

open Finset
open scoped BigOperators
namespace DotLean003.Signed
open DotLean002
variable {q : ℕ}

theorem row_ordered_link_nonnegative (B : Spectral.Family q)
    (S : Finset (Spectral.Pt q)) (hD : ∀ i j, 0 ≤ Spectral.Delta B i j) :
    0 ≤ orderedLinkDeviation B S := by
  have h : 0 ≤ Spectral.d B (through B S) := by
    unfold Spectral.d
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => hD i j) (by norm_num)
  have he := ordered_link_deviation_real B S
  have hh : (0:ℝ) ≤ (orderedLinkDeviation B S:ℝ) := by linarith only [h,he]
  exact_mod_cast hh

theorem row_omitted_excess_bound (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hm : ∀ z∈univ\S,q+1≤(linkSignature B S z).card)
    (i : Spectral.Pt q) (hi : i∈through B S)
    (w : Spectral.Pt q) (hw : w∉S) (hwi : w∉B i) :
    (∑ j∈through B S,Spectral.Delta B i j)+
      (((linkSignature B S w).card:ℝ)-((q:ℝ)+1)) ≤ (q:ℝ)+1 := by
  let g (z : Spectral.Pt q) : ℝ := ((linkSignature B S z).card:ℝ)-((q:ℝ)+1)
  have hg (z : Spectral.Pt q) (hz : z∈univ\S) : 0≤g z := by
    have hZ : (q:ℝ)+1≤((linkSignature B S z).card:ℝ) := by exact_mod_cast hm z hz
    exact sub_nonneg.mpr hZ
  have hsum : (∑ z∈univ\S,g z)=((q:ℝ)-1)*(q:ℝ)^2+(q:ℝ)+1 := by
    have hZ := tight_link_excess_sum hq B h S hs ht
    have hR := congrArg (fun a : ℤ => (a:ℝ)) hZ
    push_cast at hR
    simpa [g,add_assoc] using hR
  have hnot : w∉B i\S := fun hz => hwi (mem_sdiff.mp hz).1
  have hsub : insert w (B i\S) ⊆ univ\S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_sdiff.mpr ⟨mem_univ _,hw⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f:=g) hsub (fun z hz _ => hg z hz)
  rw [sum_insert hnot,hsum] at hle
  have hrow := Compression.tight_link_row_deviation B h S hs ht i hi
  change (∑ j∈through B S,Spectral.Delta B i j) =
    -((q:ℝ)-1)*(q:ℝ)^2 + ∑ z∈B i\S,g z at hrow
  change _+g w≤_
  linarith only [hrow,hle]

theorem row_omission_contradiction_bound (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hm : ∀ z∈univ\S,q+1≤(linkSignature B S z).card)
    (i : Spectral.Pt q) (hi : i∈through B S)
    (w : Spectral.Pt q) (hw : w∉S) (hwi : w∉B i)
    (ha : r q-(linkSignature B S w).card≤3) :
    (∑ j∈through B S,Spectral.Delta B i j)≤(q:ℝ)+4-(q:ℝ)^2 ∧
      (q:ℝ)+4-(q:ℝ)^2<0 := by
  have hsig : (linkSignature B S w).card≤r q := by
    rw [←ht]
    exact card_le_card (through_mono B (subset_insert w S))
  have haN : r q≤(linkSignature B S w).card+3 := by omega
  have haR : (r q:ℝ)≤((linkSignature B S w).card:ℝ)+3 := by exact_mod_cast haN
  unfold r at haR
  push_cast at haR
  have hg : (q:ℝ)^2-3≤((linkSignature B S w).card:ℝ)-((q:ℝ)+1) := by linarith only [haR]
  have hrow := row_omitted_excess_bound hq B h S hs ht hm i hi w hw hwi
  have hR : (4:ℝ)≤q := by exact_mod_cast hq
  have hp : 0≤((q:ℝ)-4)*((q:ℝ)+3) := mul_nonneg (by linarith) (by linarith)
  exact ⟨by linarith only [hg,hrow],by nlinarith only [hp]⟩

theorem all_tight_pairs_core_at_equality_row (hq : 4≤q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hm : ∀ z∈univ\S,q+1≤(linkSignature B S z).card)
    (hD : ∀ i j,0≤Spectral.Delta B i j) :
    ∃ T : Finset (Spectral.Pt q),
      T⊆univ\S ∧ T.card=q-1 ∧
      (∑ z∈T,(r q-(linkSignature B S z).card))=0 ∧
      Allocation.commonPoints B (through B S)=S∪T ∧
      (Allocation.commonPoints B (through B S)).card=q+1 ∧
      (∀ z∉Allocation.commonPoints B (through B S),
        linePointDegree B (through B S) z≤2*(q+1)-1) := by
  have hd := row_ordered_link_nonnegative B S hD
  obtain ⟨T,X,hTO,hTc,hX,htail,h4,h5,h6,_⟩ :=
    actual_concentrated_selection hq B h S hs ht hd hm
  have hXcap : X≤3 := by
    by_cases hq4 : q=4
    · exact h4 hq4
    · by_cases hq5 : q=5
      · have := h5 hq5
        omega
      · have := h6 (by omega)
        omega
  have hfull (z : Spectral.Pt q) (hz : z∈T) : (linkSignature B S z).card=r q := by
    have hsmall := single_le_sum (f:=fun z=>r q-(linkSignature B S z).card)
      (fun _ _=>Nat.zero_le _) hz
    rw [hX] at hsmall
    have hcap : r q-(linkSignature B S z).card≤3 := le_trans hsmall hXcap
    have hs1 : through B S⊆linkSignature B S z := by
      intro i hi
      have hzi : z∈B i := by
        by_contra hn
        have hb := row_omission_contradiction_bound hq B h S hs ht hm i hi z
          (mem_sdiff.mp (hTO hz)).2 hn hcap
        have hnon : 0≤∑ j∈through B S,Spectral.Delta B i j := sum_nonneg fun j _=>hD i j
        linarith only [hb.1,hb.2,hnon]
      change i∈through B (insert z S)
      exact mem_filter.mpr ⟨mem_univ _,insert_subset_iff.mpr ⟨hzi,(mem_filter.mp hi).2⟩⟩
    have hs2 : linkSignature B S z⊆through B S := through_mono B (subset_insert z S)
    have heq : linkSignature B S z = through B S := by
      ext j
      exact ⟨fun hj => hs2 hj,fun hj => hs1 hj⟩
    rw [heq,ht]
  have hzero : X=0 := by
    rw [←hX]
    apply sum_eq_zero
    intro z hz
    rw [hfull z hz,Nat.sub_self]
  rw [hzero] at hX htail
  simp only [add_zero] at htail
  obtain ⟨hcEq,hcCard,hcDeg⟩ :=
    actual_core_common_from_cover hq B h hc S T hs ht hd hm hTO hTc hX htail
  exact ⟨T,hTO,hTc,hX,hcEq,hcCard,hcDeg⟩

#print axioms row_ordered_link_nonnegative
#print axioms row_omitted_excess_bound
#print axioms row_omission_contradiction_bound
#print axioms all_tight_pairs_core_at_equality_row
end DotLean003.Signed
