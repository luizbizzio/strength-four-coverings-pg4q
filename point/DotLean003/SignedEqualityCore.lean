import DotLean003.SignedEqualityLines
open Finset
open scoped BigOperators
namespace DotLean003.Signed
open DotLean002
variable {q : ℕ}

/-- With nonnegative block deviations at equality, every tight link has a
zero-omission selected set. Its common set is a core of q+1 points,
and its link deviation is exactly r. -/
theorem all_tight_pairs_core_at_equality (hq : 4≤q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hmin : ∀ z∈univ\S,q+1≤(linkSignature B S z).card)
    (hD : ∀ i j,0≤Spectral.Delta B i j) :
    ∃ T : Finset (Spectral.Pt q),
      T⊆univ\S ∧ T.card=q-1 ∧
      (∑ z∈T,(r q-(linkSignature B S z).card))=0 ∧
      Allocation.commonPoints B (through B S)=S∪T ∧
      (Allocation.commonPoints B (through B S)).card=q+1 ∧
      (∀ z∉Allocation.commonPoints B (through B S),
        linePointDegree B (through B S) z≤2*(q+1)-1) ∧
      orderedLinkDeviation B S=2*(r q:ℤ) := by
  have hd : 0≤orderedLinkDeviation B S := by
    rw [link_lineOrdered_eq]
    exact line_deviation_nonnegative B _ hD
  obtain ⟨T,X,hTO,hTc,hX,htail,h4,h5,h6,_⟩ :=
    actual_concentrated_selection hq B h S hs ht hd hmin
  obtain ⟨plane,_,hmeet⟩ := actual_plane_recovery hq B h hc S hs ht hd hmin
  have hXcap : X≤3 := by
    by_cases hq4 : q=4
    · exact h4 hq4
    · by_cases hq5 : q=5
      · have := h5 hq5
        omega
      · have := h6 (by omega)
        omega
  have hTfull (z : Spectral.Pt q) (hz : z∈T) :
      (linkSignature B S z).card=r q := by
    have hsmall := single_le_sum (f:=fun z=>r q-(linkSignature B S z).card)
      (fun _ _=>Nat.zero_le _) hz
    rw [hX] at hsmall
    dsimp only at hsmall
    have hcard : ((univ : Finset (↥(through B S)))\labelSignature B S z).card =
        r q-(linkSignature B S z).card := by
      rw [card_sdiff (subset_univ _),card_univ,Fintype.card_coe,ht,labelSignature_card]
    have hcap : ((univ : Finset (↥(through B S)))\labelSignature B S z).card≤3 :=
      by rw [hcard]; omega
    have he := small_omission_signature_full hq B h S plane hmeet hD z hcap
    rw [←labelSignature_card B S z,he,card_univ,Fintype.card_coe,ht]
  have hX0 : X=0 := by
    rw [←hX]
    apply sum_eq_zero
    intro z hz
    rw [hTfull z hz,Nat.sub_self]
  rw [hX0] at hX htail
  simp only [add_zero] at htail
  obtain ⟨hC,hCcard,hCdeg⟩ :=
    actual_core_common_from_cover hq B h hc S T hs ht hd hmin hTO hTc hX htail
  refine ⟨T,hTO,hTc,hX,hC,hCcard,hCdeg,?_⟩
  rw [plane_deviation_partition B S plane]
  have hline2 (L : Finset (↥(through B S))) (hL : L∈plane.lines) :
      lineOrderedDeviation B (lineLabels B S L)=2 := by
    have hLc := plane.size L hL
    have hLne : L.Nonempty := card_pos.mp (by omega)
    have hcov := recovered_line_covers B S L hLne (fun z hz=>hmeet z hz L hL)
    have hCard : (lineLabels B S L).card=q+1 := by simp [lineLabels,hLc]
    exact (actual_line_eq_degrees hq B h _ hCard hcov hD).1
  rw [sum_congr rfl hline2,sum_const,plane.line_card]
  simp [DotLean002.planeSize,r,pow_two,nsmul_eq_mul,mul_comm]

#print axioms all_tight_pairs_core_at_equality
end DotLean003.Signed
