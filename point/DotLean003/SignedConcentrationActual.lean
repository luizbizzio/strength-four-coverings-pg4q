import DotLean003.SignedConcentration
import DotLean003.SignedLinkMoments
open Finset
open scoped BigOperators
namespace DotLean003.Signed
open DotLean002
variable {q : ℕ}

/-- An actual tight link with nonnegative deviation has q-1 selected
outside points and at most 3, 2, or 1 missing label incidences. -/
theorem actual_concentrated_selection (hq : 4 ≤ q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hd : 0≤orderedLinkDeviation B S)
    (hmin : ∀ z∈univ\S,q+1≤(linkSignature B S z).card) :
    ∃ T : Finset (Spectral.Pt q), ∃ X : ℕ,
      T⊆univ\S ∧ T.card=q-1 ∧
      (∑ z∈T,(r q-(linkSignature B S z).card))=X ∧
      (∑ z∈(univ\S)\T,((linkSignature B S z).card-(q+1)))=q+1+X ∧
      (q=4 → X≤3) ∧ (q=5 → X≤2) ∧ (6≤q → X≤1) ∧
      (X=3 → ∃ i∈T, r q-(linkSignature B S i).card=3) := by
  let O := (univ : Finset (Spectral.Pt q))\S
  let g (z : Spectral.Pt q) : ℤ := ((linkSignature B S z).card:ℤ)-((q:ℤ)+1)
  have hg0 (z : Spectral.Pt q) (hz : z∈O) : 0≤g z := by
    have hh : ((q:ℤ)+1)≤((linkSignature B S z).card:ℤ) := by
      exact_mod_cast hmin z hz
    exact sub_nonneg.mpr hh
  have hmax (z : Spectral.Pt q) : (linkSignature B S z).card≤r q := by
    rw [←ht]
    exact card_le_card (through_mono B (subset_insert z S))
  have hgU (z : Spectral.Pt q) : g z≤(q:ℤ)^2 := by
    have hh : ((linkSignature B S z).card:ℤ)≤(r q:ℤ) := by exact_mod_cast hmax z
    unfold r at hh
    push_cast at hh
    dsimp [g]
    linarith only [hh]
  have hk : 4≤k q := k_ge_four (by omega)
  have hvbig : q*4≤v q := by unfold v; exact Nat.mul_le_mul_left q hk
  have hv : q-1≤v q-2 := by
    omega
  have hO : q-1≤O.card := by
    simpa [O,card_sdiff (subset_univ S),hs] using hv
  obtain ⟨T,hTO,hTcard,hTmax⟩ :=
    Concentration.exists_top_selection O g (q-1) hO
  let X : ℕ := ∑ z∈T,(r q-(linkSignature B S z).card)
  have hXterm (z : Spectral.Pt q) :
      ((r q-(linkSignature B S z).card:ℕ):ℤ)=(q:ℤ)^2-g z := by
    rw [Nat.cast_sub (hmax z)]
    unfold r g
    push_cast
    ring
  have hX : (∑ z∈T,((q:ℤ)^2-g z))=(X:ℤ) := by
    unfold X
    push_cast
    apply sum_congr rfl
    intro z hz
    exact (hXterm z).symm
  have hTc : (T.card:ℤ)=(q:ℤ)-1 := by
    rw [hTcard,Nat.cast_sub (by omega : 1≤q)]
    norm_num
  have hgSum : (∑ z∈O,g z)=((q:ℤ)-1)*(q:ℤ)^2+(q:ℤ)+1 := by
    simpa [O,g,add_assoc] using tight_link_excess_sum hq B h S hs ht
  have hgSq : ((q:ℤ)-1)*(q:ℤ)^4-((q:ℤ)+1)^2≤∑ z∈O,(g z)^2 := by
    have hm := tight_link_second_moment hq B h S hs ht
    change orderedLinkDeviation B S =
      (∑ z∈O,(g z)^2)-((q:ℤ)-1)*(q:ℤ)^4+((q:ℤ)+1)^2 at hm
    linarith only [hm,hd]
  obtain ⟨_,_,_,h4,h5,h6,h3⟩ :=
    Concentration.concentration_bounds (q:ℤ) (by exact_mod_cast hq)
      O T hTO hTc g (fun z hz=>⟨hg0 z hz,hgU z⟩) hgSum hgSq hTmax (X:ℤ) hX
  have htailZ : (∑ z∈O\T,g z)=(q:ℤ)+1+(X:ℤ) := by
    have hx := hX
    rw [sum_sub_distrib] at hx
    simp [nsmul_eq_mul,hTc] at hx
    have he := sum_sdiff (f:=g) hTO
    rw [hgSum] at he
    linarith only [hx,he]
  have htailN : (∑ z∈O\T,((linkSignature B S z).card-(q+1)))=q+1+X := by
    have hc : ((∑ z∈O\T,((linkSignature B S z).card-(q+1)) : ℕ):ℤ)=
        ∑ z∈O\T,g z := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro z hz
      rw [Nat.cast_sub (hmin z (mem_sdiff.mp hz).1)]
      push_cast <;> rfl
    rw [htailZ] at hc
    exact_mod_cast hc
  refine ⟨T,X,hTO,hTcard,rfl,htailN,?_,?_,?_,?_⟩
  · intro hq4
    have hh := h4 (by exact_mod_cast hq4)
    exact_mod_cast hh
  · intro hq5
    have hh := h5 (by exact_mod_cast hq5)
    exact_mod_cast hh
  · intro hq6
    have hh := h6 (by exact_mod_cast hq6)
    exact_mod_cast hh
  · intro hx3
    obtain ⟨i,hi,hg3⟩ := h3 (by exact_mod_cast hx3)
    rw [←hXterm] at hg3
    exact ⟨i,hi,by exact_mod_cast hg3⟩

#print axioms actual_concentrated_selection
end DotLean003.Signed
