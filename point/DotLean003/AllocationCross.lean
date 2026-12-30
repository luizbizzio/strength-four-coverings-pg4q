import DotLean003.AllocationMultiplicity

namespace DotLean003.Allocation
noncomputable section
open Finset
open scoped BigOperators

section
variable {P I : Type*} [Fintype P] [DecidableEq P] [DecidableEq I]

def localDegree (B : I → Finset P) (A : Finset I) (z : P) : ℕ :=
  (A.filter (fun i => z∈B i)).card

theorem load_eq_localDegree (B : I → Finset P) (A : Finset I) (z : P) :
    load B A z = (localDegree B A z : ℝ) := by
  simp [load,indicator,localDegree,←sum_filter]

theorem cross_incidence (B : I → Finset P) (A J : Finset I) :
    (∑ i∈A,∑ j∈J,((B i∩B j).card:ℝ)) =
      ∑ z:P,load B A z*load B J z := by
  symm
  calc
    _ = ∑ z:P,∑ i∈A,∑ j∈J,indicator B z i*indicator B z j := by
      apply sum_congr rfl
      intro z hz
      simp only [load,sum_mul,mul_sum]
      rw [sum_comm]
    _ = ∑ i∈A,∑ j∈J,∑ z:P,indicator B z i*indicator B z j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      exact indicator_product_sum B univ i j (subset_univ _)

theorem cross_deviation_identity (B : I → Finset P) (A J : Finset I) (r : ℝ) :
    (∑ i∈A,∑ j∈J,(((B i∩B j).card:ℝ)-r)) =
      (∑ z:P,load B A z*load B J z) - (A.card:ℝ)*(J.card:ℝ)*r := by
  have he (i : I) : (∑ j∈J,(((B i∩B j).card:ℝ)-r))=
      (∑ j∈J,((B i∩B j).card:ℝ))-(J.card:ℝ)*r := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp_rw [he]
  rw [sum_sub_distrib,cross_incidence,sum_const,nsmul_eq_mul]
  ring

/-- Integrality is essential here: a positive missing multiplicity is at
least one, hence its square exceeds itself. -/
theorem integer_product_lower (a b m t : ℕ)
    (ha : m ≤ a+t) (hb : m ≤ b+t) :
    (m:ℝ)-(t:ℝ) ≤ (a:ℝ)*(b:ℝ) := by
  have h : m ≤ a*b+t := by
    by_cases hmt : m ≤ t
    · omega
    · have h1 : 1 ≤ b := by omega
      have hh := Nat.mul_le_mul_left a h1
      simp only [Nat.mul_one] at hh
      omega
  have hR : (m:ℝ) ≤ (a:ℝ)*(b:ℝ)+(t:ℝ) := by exact_mod_cast h
  linarith

/-- For any actual block family, use the two triple degree inequalities
and the common endpoint to obtain the cross-edge count. -/
theorem cross_degree_lower (B : I → Finset P)
    (A J U : Finset I) (S : Finset P) (x : P) (m : ℕ) (r : ℝ)
    (hx : x∈S)
    (hxA : ∀ i∈A,x∈B i) (hxJ : ∀ j∈J,x∈B j)
    (ha : ∀ z∉S,m ≤ localDegree B A z + localDegree B U z)
    (hj : ∀ z∉S,m ≤ localDegree B J z + localDegree B U z) :
    (m:ℝ)*((Fintype.card P:ℝ)-(S.card:ℝ)) -
      (∑ z∈univ\S,load B U z) - (r-1)*(A.card:ℝ)*(J.card:ℝ)
        ≤ ∑ i∈A,∑ j∈J,(((B i∩B j).card:ℝ)-r) := by
  classical
  let W := (univ : Finset P) \ S
  have hnon (z : P) : 0 ≤ load B A z*load B J z := by
    rw [load_eq_localDegree,load_eq_localDegree]
    positivity
  have hxW : x ∉ W := by simp [W,hx]
  have hxAc : load B A x = (A.card:ℝ) := by
    rw [load_eq_localDegree,localDegree,filter_eq_self.mpr hxA]
  have hxJc : load B J x = (J.card:ℝ) := by
    rw [load_eq_localDegree,localDegree,filter_eq_self.mpr hxJ]
  have hlower : ((A.card:ℝ)*(J.card:ℝ))+(∑ z∈W,load B A z*load B J z)
      ≤ ∑ z:P,load B A z*load B J z := by
    have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (insert x W))
      (fun z _ _ => hnon z)
    rwa [sum_insert hxW,hxAc,hxJc] at hh
  have hw : ∑ z∈W,((m:ℝ)-load B U z)
      ≤ ∑ z∈W,load B A z*load B J z := by
    apply sum_le_sum
    intro z hz
    have hout : z∉S := (mem_sdiff.mp hz).2
    rw [load_eq_localDegree,load_eq_localDegree,load_eq_localDegree]
    exact integer_product_lower _ _ _ _ (ha z hout) (hj z hout)
  have hcW : (W.card:ℝ) = (Fintype.card P:ℝ)-(S.card:ℝ) := by
    unfold W
    rw [card_sdiff (subset_univ S),Nat.cast_sub (card_le_card (subset_univ S))]
    simp
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hcW] at hw
  rw [cross_deviation_identity]
  change _ - (∑ z∈W,load B U z) - _ ≤ _
  nlinarith only [hlower,hw]

/-- The omitted selected points account for the entire outside-incidence
correction on retained labels. -/
theorem outside_degree_sum (B : I → Finset P) (U : Finset I) (S : Finset P)
    (k : ℕ) (hk : ∀ i∈U,(B i).card=k) :
    (∑ z∈univ\S,load B U z) =
      ((k:ℝ)-(S.card:ℝ))*(U.card:ℝ) +
      ∑ i∈U,((S\B i).card:ℝ) := by
  classical
  calc
    _ = ∑ i∈U,∑ z∈univ\S,indicator B z i := by
      unfold load
      rw [sum_comm]
    _ = ∑ i∈U,((B i\S).card:ℝ) := by
      apply sum_congr rfl
      intro i hi
      have he : ((univ:Finset P)\S).filter (fun z=>z∈B i) = B i\S := by
        ext z
        simp [and_comm]
      unfold indicator
      rw [←sum_filter,he]
      simp
    _ = (∑ i∈U,((k:ℝ)-(S.card:ℝ)))+(∑ i∈U,((S\B i).card:ℝ)) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have h1 : B i\S = B i\(B i∩S) := by ext z; simp <;> tauto
      have h2 : S\B i = S\(B i∩S) := by ext z; simp <;> tauto
      rw [h1,h2,card_sdiff inter_subset_left,card_sdiff inter_subset_right]
      rw [Nat.cast_sub (card_le_card inter_subset_left),
        Nat.cast_sub (card_le_card inter_subset_right),hk i hi]
      ring
    _ = _ := by simp [nsmul_eq_mul,mul_comm] <;> ring

/-- General-order cross-edge bound from the manuscript, including the
measured missing selected incidences, with no unexplained moment assumptions. -/
theorem cross_bound_from_incidence (B : I → Finset P)
    (A J U : Finset I) (S : Finset P) (x : P)
    (q h X : ℝ) (m k : ℕ)
    (hcards : (A.card:ℝ)=h ∧ (J.card:ℝ)=h ∧ (U.card:ℝ)=rad q-h)
    (hsize : (S.card:ℝ)=ell q ∧ (Fintype.card P:ℝ)=vol q)
    (hm : (m:ℝ)=ell q) (hK : (k:ℝ)=block q)
    (hk : ∀ i∈U,(B i).card=k)
    (hmiss : ∑ i∈U,((S\B i).card:ℝ) ≤ X-h)
    (hx : x∈S)
    (hxA : ∀ i∈A,x∈B i) (hxJ : ∀ j∈J,x∈B j)
    (ha : ∀ z∉S,m ≤ localDegree B A z + localDegree B U z)
    (hj : ∀ z∉S,m ≤ localDegree B J z + localDegree B U z) :
    crossBound q h X ≤ ∑ i∈A,∑ j∈J,(((B i∩B j).card:ℝ)-rad q) := by
  have hbound := cross_degree_lower B A J U S x m (rad q) hx hxA hxJ ha hj
  rw [outside_degree_sum B U S k hk,hcards.1,hcards.2.1,hcards.2.2,
    hsize.1,hsize.2,hm,hK] at hbound
  rw [←crossBound_identity]
  nlinarith only [hbound,hmiss]

end
#print axioms cross_degree_lower
#print axioms cross_bound_from_incidence
end
end DotLean003.Allocation
