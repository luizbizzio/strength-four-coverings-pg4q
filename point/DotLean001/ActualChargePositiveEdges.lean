import DotLean001.ActualChargeNegative
open Finset
open scoped BigOperators
namespace DotLean001

-- For an ordered block edge (i,j), an ordered use pair can have either
-- orientation of (x,y), with x common and y in i\j.  A chosen use
-- belongs to this set regardless of how the tight neighbor was chosen.
def orientedUseCandidates (B : Family b) (q : Fin b×Fin b) : Finset (Point×Point) :=
  ((B q.1∩B q.2).product (B q.1\B q.2)) ∪
    ((B q.1\B q.2).product (B q.1∩B q.2))

theorem oriented_use_candidate_card_bound (B : Family b) (h : IsCovering B)
    (q : Fin b×Fin b) : (orientedUseCandidates B q).card≤800 := by
  classical
  rcases q with ⟨i,j⟩
  let s := (B i∩B j).card
  let t := (B i\B j).card
  have hsum : s+t=40 := by
    let A := B i∩B j
    let C := B i\B j
    have he : A∪C=B i := by
      ext z
      simp only [A,C,mem_union,mem_inter,mem_sdiff]
      tauto
    have hd : Disjoint A C := by
      rw [disjoint_left]
      intro z hz hc
      exact (mem_sdiff.mp hc).2 (mem_inter.mp hz).2
    have hh := congrArg Finset.card he
    rw [card_union_of_disjoint hd,h.1 i] at hh
    exact hh
  have hsumZ : (s:ℤ)+(t:ℤ)=40 := by exact_mod_cast hsum
  have hprod : 2*(s:ℤ)*(t:ℤ)≤800 := by
    have he : (t:ℤ)=40-(s:ℤ) := by omega
    rw [he]
    nlinarith [sq_nonneg ((s:ℤ)-20)]
  have hprodNat : s*t+t*s≤800 := by
    have he : ((s*t+t*s:Nat):ℤ)=2*(s:ℤ)*(t:ℤ) := by push_cast; ring
    rw [←he] at hprod
    exact_mod_cast hprod
  unfold orientedUseCandidates
  calc
    _ ≤ ((B i∩B j).product (B i\B j)).card+
        ((B i\B j).product (B i∩B j) ).card := by first | exact card_union_le | exact card_union_le _ _
    _ = s*t+t*s := by simp [s,t,card_product]
    _ ≤ _ := hprodNat

theorem positive_use_double_count (B : Family b)
    (P : Finset (Point×Point)) (uses : Point×Point→Finset (Fin b×Fin b)) :
    (∑ p∈P,∑ q∈uses p,positiveBlockWeight B q)=
      ∑ q : Fin b×Fin b,((P.filter (fun p=>q∈uses p)).card:ℤ)*positiveBlockWeight B q := by
  classical
  have hterm (p : Point×Point) :
      (∑ q∈uses p,positiveBlockWeight B q)=
        ∑ q : Fin b×Fin b,if q∈uses p then positiveBlockWeight B q else 0 := by
    rw [←sum_filter]
    have hf : (univ.filter (fun q=>q∈uses p))=uses p := by ext q; simp
    rw [hf]
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [←sum_filter]
  simp [nsmul_eq_mul]

theorem positive_edge_capacity_weighted (B : Family b) (q : Fin b×Fin b) :
    800*positiveBlockWeight B q≤24*((34+orderedBlockDev B q)*positiveBlockWeight B q) := by
  by_cases h : 2≤orderedBlockDev B q
  · have hc := positive_edge_capacity (orderedBlockDev B q) h
    have hn := positive_block_weight_nonneg B q
    have hb := mul_le_mul_of_nonneg_right (le_of_lt hc) hn
    calc
      _ ≤ (24*(26+orderedBlockDev B q+8))*positiveBlockWeight B q := hb
      _ = _ := by ring
  · simp [positiveBlockWeight,h]

-- Each residual has scaled contribution 2 and cross-positive-energy
-- at least 48.  All uses of a fixed directed block edge are bounded
-- by 2*s*(40-s)≤800. No fractional allocation function is required:
-- aggregate double counting proves the same capacity inequality.
theorem global_positive_edge_residual_bound (B : Family b) (h : IsCovering B)
    (P : Finset (Point×Point)) (uses : Point×Point→Finset (Fin b×Fin b))
    (hrow : ∀ p∈P,48≤∑ q∈uses p,positiveBlockWeight B q)
    (hshape : ∀ p∈P,∀ q∈uses p,p∈orientedUseCandidates B q) :
    2*(P.card:ℤ)≤∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*positiveBlockWeight B q := by
  classical
  have hlow : (∑ _p∈P,(48:ℤ))≤∑ p∈P,∑ q∈uses p,positiveBlockWeight B q :=
    sum_le_sum hrow
  rw [positive_use_double_count] at hlow
  simp only [sum_const,nsmul_eq_mul] at hlow
  have hh (q : Fin b×Fin b) :
      (P.filter (fun p=>q∈uses p)).card≤800 := by
    have hsub : P.filter (fun p=>q∈uses p)⊆orientedUseCandidates B q := by
      intro p hp
      exact hshape p (mem_filter.mp hp).1 q (mem_filter.mp hp).2
    exact le_trans (card_le_card hsub) (oriented_use_candidate_card_bound B h q)
  have hupper :
      (∑ q : Fin b×Fin b,((P.filter (fun p=>q∈uses p)).card:ℤ)*positiveBlockWeight B q)≤
      ∑ q : Fin b×Fin b,24*((34+orderedBlockDev B q)*positiveBlockWeight B q) := by
    apply sum_le_sum
    intro q _
    have hc : (((P.filter (fun p=>q∈uses p)).card:Nat):ℤ)≤800 := by exact_mod_cast hh q
    exact le_trans (mul_le_mul_of_nonneg_right hc (positive_block_weight_nonneg B q))
      (positive_edge_capacity_weighted B q)
  rw [←mul_sum] at hupper
  linarith

theorem split_block_weights (B : Family b) (q : Fin b×Fin b) :
    negativeBlockWeight B q+positiveBlockWeight B q=
      orderedBlockDev B q*(orderedBlockDev B q-1) := by
  unfold negativeBlockWeight positiveBlockWeight
  by_cases hn : orderedBlockDev B q<0
  · have hp : ¬2≤orderedBlockDev B q := by omega
    simp [hn,hp]
  · by_cases hp : 2≤orderedBlockDev B q
    · simp [hn,hp]
    · have heq : orderedBlockDev B q=0 ∨ orderedBlockDev B q=1 := by omega
      rcases heq with heq|heq <;> simp [heq]

theorem sum_negative_positive_block_weights (B : Family b) :
    (∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*negativeBlockWeight B q)+
      (∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*positiveBlockWeight B q)=
      ∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*orderedBlockDev B q*(orderedBlockDev B q-1) := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [←mul_add,split_block_weights]
  ring

#print axioms oriented_use_candidate_card_bound
#print axioms positive_use_double_count
#print axioms global_positive_edge_residual_bound
#print axioms sum_negative_positive_block_weights
end DotLean001
