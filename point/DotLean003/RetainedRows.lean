import DotLean003.CompressionIncidence
import DotLean003.Regularity

namespace DotLean003
namespace Compression
open Finset Matrix
open scoped BigOperators
open DotLean002
set_option maxHeartbeats 2000000

section RemovalIdentity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The corrected removal identity restores the internal removed pairs
after subtracting the removed rows twice. No nonnegativity is assumed. -/
theorem retained_rows_identity (A : Matrix ι ι ℝ) (hA : ∀ i j,A i j=A j i)
    (I W : Finset ι) (hWI : W ⊆ I) :
    rectSum A (I\W) (I\W)/2 = rectSum A I I/2 -
      (∑ i∈W,∑ j∈I,A i j)+rectSum A W W/2 := by
  let U := I\W
  have hdis : Disjoint U W := by
    apply disjoint_left.mpr
    intro i hi hw
    exact (mem_sdiff.mp hi).2 hw
  have hUnion : U∪W=I := by
    ext i
    simp only [U,mem_union,mem_sdiff]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hWI h
    · intro hi
      by_cases hw : i∈W
      · exact Or.inr hw
      · exact Or.inl ⟨hi,hw⟩
  have hrect := rect_union A hA U W hdis
  rw [hUnion] at hrect
  have hcross : rectSum A W I = rectSum A W U+rectSum A W W := by
    rw [←hUnion]
    unfold rectSum
    simp_rw [sum_union hdis,sum_add_distrib]
  rw [rect_sum_symmetric A hA W U] at hcross
  change rectSum A U U/2 = rectSum A I I/2-rectSum A W I+rectSum A W W/2
  linarith only [hrect,hcross]

end RemovalIdentity

variable {q : ℕ}

theorem row_intersection_count (B : Spectral.Family q) (T : Finset (Spectral.Pt q))
    (i : Spectral.Pt q) :
    (∑ j∈T,((B i∩B j).card:ℝ)) =
      ∑ z∈B i,((T.filter (fun j => z∈B j)).card:ℝ) := by
  have ht (j : Spectral.Pt q) :
      ((B i∩B j).card:ℝ)=∑ z∈B i,if z∈B j then (1:ℝ) else 0 := by
    rw [←sum_filter]
    have hfilter : (B i).filter (fun z=>z∈B j)=B i∩B j := by ext z; simp
    rw [hfilter]
    simp
  simp_rw [ht]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [←sum_filter]
  simp

theorem signature_filter_eq (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (z : Spectral.Pt q) :
    (through B S).filter (fun j=>z∈B j)=through B (insert z S) := by
  ext j
  simp [through,insert_subset_iff,and_comm]

/-- Exact signed row sum inside a tight pair link. The triple excess
is taken from actual indexed blocks, not supplied as an independent vector. -/
theorem tight_link_row_deviation (B : Spectral.Family q) (h : Spectral.Regular q B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q) (i : Spectral.Pt q)
    (hi : i∈through B S) :
    (∑ j∈through B S,Spectral.Delta B i j) =
      -((q:ℝ)-1)*(q:ℝ)^2+
        ∑ z∈B i\S,(((through B (insert z S)).card:ℝ)-((q:ℝ)+1)) := by
  have hSB : S⊆B i := (mem_filter.mp hi).2
  have hsplit : (∑ z∈B i,((through B (insert z S)).card:ℝ)) =
      (∑ z∈B i\S,((through B (insert z S)).card:ℝ))+
       ∑ z∈S,((through B (insert z S)).card:ℝ) :=
    (sum_sdiff hSB).symm
  have hin : (∑ z∈S,((through B (insert z S)).card:ℝ)) = 2*(r q:ℝ) := by
    calc
      _ = ∑ _z∈S,(r q:ℝ) := by
        apply sum_congr rfl
        intro z hz
        rw [insert_eq_of_mem hz,ht]
      _ = _ := by simp [hs,nsmul_eq_mul]
  have hcard : ((B i\S).card:ℝ)=(k q:ℝ)-2 := by
    rw [card_sdiff hSB,Nat.cast_sub (card_le_card hSB),hs,h.uniform]
    norm_num
  have hout :
      (∑ z∈B i\S,((through B (insert z S)).card:ℝ)) =
      ((k q:ℝ)-2)*((q:ℝ)+1)+
        ∑ z∈B i\S,(((through B (insert z S)).card:ℝ)-((q:ℝ)+1)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hcard]
    ring
  have hterm (j : Spectral.Pt q) : Spectral.Delta B i j =
      ((B i∩B j).card:ℝ)-(r q:ℝ)-
        (if j=i then (k q:ℝ)-(r q:ℝ) else 0) := by
    by_cases he : j=i
    · subst j
      simp [Spectral.Delta,h.uniform]
    · simp [Spectral.Delta,he,Ne.symm he]
  have hdiag : (∑ j∈through B S,if j=i then (k q:ℝ)-(r q:ℝ) else 0) =
      (k q:ℝ)-(r q:ℝ) := by simp [hi]
  have hΔ : (∑ j∈through B S,Spectral.Delta B i j) =
      (∑ j∈through B S,((B i∩B j).card:ℝ))-(r q:ℝ)^2-((k q:ℝ)-(r q:ℝ)) := by
    simp_rw [hterm]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,ht,hdiag,pow_two]
  rw [hΔ,row_intersection_count]
  simp_rw [signature_filter_eq]
  rw [hsplit,hin,hout]
  -- The remaining identity is a polynomial in q. The outer excess sum
  -- occurs on both sides and cancels.
  simp only [k,r,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  ring

/-- A full signature contributes exactly Q=q² to every row of its tight
link. The remaining triple excesses are nonnegative by global strength-4
coverage. -/
theorem row_deviation_full_points_lower (hq : 4 ≤ q) (B : Spectral.Family q)
    (h : Spectral.Regular q B)
    (cover : Covers (v q) (k q) 4 (v q) B)
    (S F : Finset (Spectral.Pt q)) (hs : S.card=2)
    (ht : (through B S).card=r q)
    (hF : F⊆univ\S)
    (hfull : ∀ z∈F, (through B (insert z S)).card=r q)
    (i : Spectral.Pt q) (hi : i∈through B S) :
    -((q:ℝ)-1)*(q:ℝ)^2+(F.card:ℝ)*(q:ℝ)^2 ≤
      ∑ j∈through B S,Spectral.Delta B i j := by
  have hsub : F⊆B i\S := by
    intro z hz
    have hlabels : through B (insert z S)⊆through B S :=
      through_mono B (subset_insert z S)
    have heq : through B (insert z S)=through B S :=
      eq_of_subset_of_card_le hlabels (by rw [hfull z hz,ht])
    have hi' : i∈through B (insert z S) := by rwa [heq]
    have hzB : z∈B i := (mem_filter.mp hi').2 (mem_insert_self _ _)
    exact mem_sdiff.mpr ⟨hzB,(mem_sdiff.mp (hF hz)).2⟩
  let e (z : Spectral.Pt q) := ((through B (insert z S)).card:ℝ)-((q:ℝ)+1)
  have hnon (z : Spectral.Pt q) (hz : z∈B i\S) : 0≤e z := by
    have hs3 : (insert z S).card=3 := by rw [card_insert_of_not_mem (mem_sdiff.mp hz).2,hs]
    have hm := triple_min (by omega : 3≤q) cover (insert z S) hs3
    have hm' : (q:ℝ)+1 ≤ ((through B (insert z S)).card:ℝ) := by exact_mod_cast hm
    exact sub_nonneg.mpr hm'
  have he (z : Spectral.Pt q) (hz : z∈F) : e z=(q:ℝ)^2 := by
    dsimp [e]
    rw [hfull z hz]
    unfold r
    push_cast
    ring
  have hsum : (F.card:ℝ)*(q:ℝ)^2 = ∑ z∈F,e z := by
    symm
    calc
      _ = ∑ _z∈F,(q:ℝ)^2 := by
        apply sum_congr rfl
        exact he
      _ = _ := by simp [nsmul_eq_mul]
  have hle : ∑ z∈F,e z ≤ ∑ z∈B i\S,e z :=
    sum_le_sum_of_subset_of_nonneg hsub (fun z hz _=>hnon z hz)
  rw [tight_link_row_deviation B h S hs ht i hi]
  change _ ≤ -((q:ℝ)-1)*(q:ℝ)^2+(∑ z∈B i\S,e z)
  linarith only [hsum,hle]

/-- The removal identity specialized to the actual signed deviations. -/
theorem retained_deviation_identity (B : Spectral.Family q)
    (I W : Finset (Spectral.Pt q)) (hWI : W⊆I) :
    Spectral.d B (I\W) =
      Spectral.d B I-(∑ i∈W,∑ j∈I,Spectral.Delta B i j)+Spectral.d B W :=
  retained_rows_identity (Spectral.Delta B) (Spectral.block_deviation_symmetric B)
    I W hWI

/-- A singleton removed set has zero internal deviation. -/
theorem singleton_deviation_zero (B : Spectral.Family q) (i : Spectral.Pt q) :
    Spectral.d B {i}=0 := by simp [Spectral.d,Spectral.Delta]

#print axioms tight_link_row_deviation
#print axioms row_deviation_full_points_lower
#print axioms retained_deviation_identity
end Compression
end DotLean003
