import DotLean003.SignedConcentration
import DotLean003.SignedLinkMoments
import DotLean003.Regularity
import DotLean003.AllocationArithmetic

/-! The actual source polynomial bound from the tight-link second moment
and finite selected/tail sum-of-squares bounds. -/

namespace DotLean003
namespace Compression
open Finset
open scoped BigOperators
open DotLean002
set_option maxHeartbeats 2000000

variable {q : ℕ}

/-- Formula (3.1) / concentration polynomial for every selected set
with the stipulated omission and tail counts. No assumed geometry. -/
theorem actual_source_polynomial_bound (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (S T : Finset (Spectral.Pt q)) (hS : S.card=2)
    (hI : (through B S).card=r q) (hT : T ⊆ univ\S) (hTc : T.card=q-1)
    (X : ℕ) (hX : ∑ z ∈ T,(r q-(through B (insert z S)).card)=X)
    (hTail : ∑ z ∈ (univ\S)\T,((through B (insert z S)).card-(q+1))=q+1+X) :
    Spectral.d B (through B S) ≤ Allocation.poly (q:ℝ) (X:ℝ) := by
  let O := (univ : Finset (Spectral.Pt q))\S
  let Q : ℤ := (q:ℤ)^2
  let L : ℤ := (q:ℤ)+1
  let g (z : Spectral.Pt q) : ℤ := ((through B (insert z S)).card:ℤ)-L
  let a (z : Spectral.Pt q) : ℤ := Q-g z
  have hmax (z : Spectral.Pt q) : (through B (insert z S)).card ≤ r q := by
    rw [←hI]
    exact card_le_card (through_mono B (subset_insert z S))
  have hmin (z : Spectral.Pt q) (hz : z ∈ O) : q+1 ≤ (through B (insert z S)).card := by
    apply triple_min (by omega : 3 ≤ q) cover
    rw [card_insert_of_not_mem (mem_sdiff.mp hz).2,hS]
  have hg0 (z : Spectral.Pt q) (hz : z ∈ O) : 0 ≤ g z := by
    have hh : L ≤ ((through B (insert z S)).card:ℤ) := by
      dsimp [L]
      exact_mod_cast hmin z hz
    exact sub_nonneg.mpr hh
  have hmiss (z : Spectral.Pt q) : ((r q-(through B (insert z S)).card:ℕ):ℤ)=a z := by
    rw [Nat.cast_sub (hmax z)]
    dsimp [a,Q,g,L]
    unfold r
    push_cast
    ring
  have ha0 (z : Spectral.Pt q) : 0 ≤ a z := by rw [←hmiss]; exact Int.natCast_nonneg _
  have hXz : ∑ z ∈ T,a z=(X:ℤ) := by
    simp_rw [←hmiss,←Nat.cast_sum,hX]
  have hTailZ : ∑ z ∈ O\T,g z=L+(X:ℤ) := by
    have hs : ((∑ z ∈ O\T,((through B (insert z S)).card-(q+1)):ℕ):ℤ)=
        ∑ z ∈ O\T,g z := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro z hz
      rw [Nat.cast_sub (hmin z (mem_sdiff.mp hz).1)]
      push_cast <;> rfl
    change ∑ z ∈ O\T,((through B (insert z S)).card-(q+1))=q+1+X at hTail
    rw [hTail] at hs
    push_cast at hs
    dsimp [L]
    omega
  have hTcZ : (T.card:ℤ)=(q:ℤ)-1 := by
    rw [hTc,Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  have hTop : ∑ z ∈ T,(g z)^2 =
      ((q:ℤ)-1)*Q^2-2*Q*(X:ℤ)+∑ z ∈ T,(a z)^2 := by
    have ht (z : Spectral.Pt q) : (g z)^2=Q^2-2*Q*a z+(a z)^2 := by
      dsimp [a]
      ring
    simp_rw [ht,sum_add_distrib,sum_sub_distrib,←mul_sum,hXz]
    simp [nsmul_eq_mul,hTcZ]
  have hTopSq := Concentration.square_sum_bound T a (fun z _=>ha0 z)
  rw [hXz] at hTopSq
  have hTailSq := Concentration.square_sum_bound (O\T) g
    (fun z hz=>hg0 z (mem_sdiff.mp hz).1)
  rw [hTailZ] at hTailSq
  have hsplit := sum_sdiff (f:=fun z=>(g z)^2) hT
  change (∑ z ∈ O\T,(g z)^2)+∑ z ∈ T,(g z)^2=∑ z ∈ O,(g z)^2 at hsplit
  have hM := Signed.tight_link_second_moment hq B hB S hS hI
  change Signed.orderedLinkDeviation B S =
    (∑ z ∈ O,(g z)^2)-((q:ℤ)-1)*(q:ℤ)^4+((q:ℤ)+1)^2 at hM
  have hpoly : Signed.orderedLinkDeviation B S ≤ 2*Concentration.P (q:ℤ) (X:ℤ) := by
    dsimp [Q,L] at hTop hTailSq
    unfold Concentration.P
    nlinarith only [hTop,hTopSq,hTailSq,hsplit,hM]
  have hReal : (Signed.orderedLinkDeviation B S:ℝ) ≤ 
      ((2*Concentration.P (q:ℤ) (X:ℤ):ℤ):ℝ) := by exact_mod_cast hpoly
  rw [Signed.ordered_link_deviation_real] at hReal
  have hp : (Concentration.P (q:ℤ) (X:ℤ):ℝ)=Allocation.poly (q:ℝ) (X:ℝ) := by
    unfold Concentration.P Allocation.poly Allocation.ell
    push_cast
    ring
  rw [Int.cast_mul,hp] at hReal
  norm_num at hReal
  linarith only [hReal]

#print axioms actual_source_polynomial_bound
end Compression
end DotLean003
