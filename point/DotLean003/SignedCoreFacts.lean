import DotLean003.SignedPlaneLines
import DotLean003.AllocationCore

open Finset
open scoped BigOperators
namespace DotLean003.Signed
open DotLean002
variable {q : ℕ}

theorem fullPoints_eq_common (B : Spectral.Family q) (U : Finset (Spectral.Pt q)) :
    lineFullPoints B U=Allocation.commonPoints B U := by
  ext z
  rw [fullPoints_iff]
  simp [Allocation.commonPoints]

/-- Lemma 3.5: zero selected omissions give exactly q+1 common points,
and any point outside them occurs in at most 2q+1 of the core's labels. -/
theorem actual_zero_omission_core (hq : 4≤q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (S T : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hmin : ∀ z∈univ\S,q+1≤(linkSignature B S z).card)
    (hTO : T⊆univ\S) (hTc : T.card=q-1)
    (hX0 : (∑ z∈T,(r q-(linkSignature B S z).card))=0)
    (htail : (∑ z∈(univ\S)\T,((linkSignature B S z).card-(q+1)))=q+1)
    (hdBound : orderedLinkDeviation B S≤2*(r q:ℤ)) :
    lineFullPoints B (through B S)=S∪T ∧
    (lineFullPoints B (through B S)).card=q+1 ∧
    ∀ z∉lineFullPoints B (through B S),
      linePointDegree B (through B S) z≤2*(q+1)-1 := by
  classical
  let O := (univ : Finset (Spectral.Pt q))\S
  let Z := O\T
  let C := lineFullPoints B (through B S)
  let g (z : Spectral.Pt q) : ℤ := ((linkSignature B S z).card:ℤ)-((q:ℤ)+1)
  have hsigLe (z : Spectral.Pt q) : (linkSignature B S z).card≤r q := by
    rw [←ht]
    exact card_le_card (through_mono B (subset_insert z S))
  have hTfull (z : Spectral.Pt q) (hz : z∈T) : (linkSignature B S z).card=r q := by
    have hh := single_le_sum (f:=fun z=>r q-(linkSignature B S z).card)
      (fun _ _=>Nat.zero_le _) hz
    rw [hX0] at hh
    dsimp only at hh
    have hm := hsigLe z
    omega
  have hCmem (z : Spectral.Pt q) : z∈C ↔ (linkSignature B S z).card=r q := by
    simp [C,lineFullPoints,through_degree_as_signature,ht]
  have htailCap (z : Spectral.Pt q) (hz : z∈Z) :
      (linkSignature B S z).card≤2*(q+1) := by
    have hh := single_le_sum (f:=fun z=>(linkSignature B S z).card-(q+1))
      (fun _ _=>Nat.zero_le _) hz
    change _≤∑ z∈Z,((linkSignature B S z).card-(q+1)) at hh
    rw [htail] at hh
    dsimp only at hh
    omega
  have hsep : 2*(q+1)<r q := by
    have hmul := Nat.mul_le_mul_left q (show 4≤q from hq)
    unfold r
    rw [pow_two]
    omega
  have hCeq : C=S∪T := by
    ext z
    rw [hCmem]
    constructor
    · intro hz
      apply Classical.byContradiction
      intro hnot
      have hnS : z∉S := fun hs=>hnot (mem_union.mpr (Or.inl hs))
      have hnT : z∉T := fun ht=>hnot (mem_union.mpr (Or.inr ht))
      have hzZ : z∈Z := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hnS⟩,hnT⟩
      have hh := htailCap z hzZ
      omega
    · intro hz
      rcases mem_union.mp hz with hz|hz
      · rw [link_signature_if_mem_pair B S z hz,ht]
      · exact hTfull z hz
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro z hzS hzT
    exact (mem_sdiff.mp (hTO hzT)).2 hzS
  have hCardC : C.card=q+1 := by
    rw [hCeq,card_union_of_disjoint hdisj,hs,hTc]
    omega
  refine ⟨hCeq,hCardC,?_⟩
  intro z hz
  change z∉C at hz
  have hz' : z∉S∪T := by rwa [hCeq] at hz
  have hzZ : z∈Z := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
      fun hzS=>hz' (mem_union.mpr (Or.inl hzS))⟩,
      fun hzT=>hz' (mem_union.mpr (Or.inr hzT))⟩
  rw [through_degree_as_signature]
  apply le_of_not_gt
  intro hn
  have hzSig : (linkSignature B S z).card=2*(q+1) := by
    have hh := htailCap z hzZ
    omega
  have hzG : g z=(q:ℤ)+1 := by
    dsimp [g]
    rw [hzSig]
    push_cast
    ring
  have hTg (i : Spectral.Pt q) (hi : i∈T) : g i=(q:ℤ)^2 := by
    dsimp [g]
    rw [hTfull i hi]
    unfold r
    push_cast
    ring
  have hTsecond : (∑ i∈T,(g i)^2)=((q:ℤ)-1)*(q:ℤ)^4 := by
    calc
      _ = ∑ _i∈T,(q:ℤ)^4 := sum_congr rfl (fun i hi=>by rw [hTg i hi]; ring)
      _ = _ := by simp [nsmul_eq_mul,hTc,Nat.cast_sub (by omega : 1≤q)]
  have hZsecond : ((q:ℤ)+1)^2≤∑ i∈Z,(g i)^2 := by
    rw [←hzG]
    exact single_le_sum (fun i _=>sq_nonneg (g i)) hzZ
  have hsplt := sum_sdiff (f:=fun i=>(g i)^2) hTO
  change (∑ i∈Z,(g i)^2)+(∑ i∈T,(g i)^2)=∑ i∈O,(g i)^2 at hsplt
  have hm := tight_link_second_moment hq B h S hs ht
  change orderedLinkDeviation B S=
    (∑ i∈O,(g i)^2)-((q:ℤ)-1)*(q:ℤ)^4+((q:ℤ)+1)^2 at hm
  have hqz : (4:ℤ)≤q := by exact_mod_cast hq
  unfold r at hdBound
  push_cast at hdBound
  nlinarith only [hTsecond,hZsecond,hsplt,hm,hdBound,hqz]

theorem actual_core_common_from_cover (hq : 4≤q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (hc : Covers (v q) (k q) 4 (v q) B)
    (S T : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hd : 0≤orderedLinkDeviation B S)
    (hmin : ∀ z∈univ\S,q+1≤(linkSignature B S z).card)
    (hTO : T⊆univ\S) (hTc : T.card=q-1)
    (hX0 : (∑ z∈T,(r q-(linkSignature B S z).card))=0)
    (htail : (∑ z∈(univ\S)\T,((linkSignature B S z).card-(q+1)))=q+1) :
    Allocation.commonPoints B (through B S)=S∪T ∧
    (Allocation.commonPoints B (through B S)).card=q+1 ∧
    ∀ z∉Allocation.commonPoints B (through B S),
      linePointDegree B (through B S) z≤2*(q+1)-1 := by
  obtain ⟨plane,_,hm⟩ := actual_plane_recovery hq B h hc S hs ht hd hmin
  have hbound := actual_link_plane_bound hq B h S plane hm
  rw [←fullPoints_eq_common]
  exact actual_zero_omission_core hq B h S T hs ht hmin hTO hTc hX0 htail hbound

#print axioms actual_zero_omission_core
#print axioms actual_core_common_from_cover
end DotLean003.Signed
