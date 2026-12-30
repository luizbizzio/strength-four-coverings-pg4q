import DotLean001.RigidityCount
open Finset
open scoped BigOperators
namespace DotLean001

theorem supportDegree_sum (E : Finset (Finset PLabel)) (hcard : ∀ A∈E,A.card=4) :
    (∑ v : PLabel,supportDegree E v)=4*E.card := by
  have h (v : PLabel) : supportDegree E v = ∑ A∈E, if v∈A then (1:Nat) else 0 := by
    rw [←sum_filter]
    simp [supportDegree]
  simp_rw [h]
  rw [sum_comm]
  have hh (A : Finset PLabel) : (∑ v : PLabel,if v∈A then (1:Nat) else 0)=A.card := by
    rw [←sum_filter]
    have he : (univ.filter (fun v : PLabel => v∈A))=A := by ext v; simp
    rw [he]
    simp
  simp_rw [hh]
  calc
    (∑ A∈E,A.card)=∑ _A∈E,(4:Nat) := sum_congr rfl hcard
    _ = 4*E.card := by simp [Nat.mul_comm]

theorem load_lt_degree_third (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (v : PLabel) (hw : ∀ A∈E,w A<1/3) (hd : 0<supportDegree E v) :
    load E w v<(supportDegree E v:ℝ)/3 := by
  unfold load supportDegree at *
  rw [←sum_filter]
  have hpos : (E.filter (fun A => v∈A)).Nonempty := card_pos.mp hd
  obtain ⟨A,hA⟩ := hpos
  have h : (∑ B∈E.filter (fun B => v∈B),w B) < ∑ _B∈E.filter (fun B => v∈B),(1:ℝ)/3 :=
    sum_lt_sum (fun B hB => le_of_lt (hw B (mem_filter.mp hB).1)) ⟨A,hA,hw A (mem_filter.mp hA).1⟩
  simpa [nsmul_eq_mul,div_eq_mul_inv] using h

theorem saturated_degree_ge_four (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (v : PLabel) (hw : ∀ A∈E,w A<1/3) (hl : load E w v=1) :
    4≤supportDegree E v := by
  have hp : 0<supportDegree E v := by
    by_contra! hn
    have hz : (E.filter (fun A => v∈A)).card=0 := by simpa [supportDegree] using hn
    have he := card_eq_zero.mp hz
    unfold load at hl
    rw [←sum_filter,he] at hl
    norm_num at hl
  have ht := load_lt_degree_third E w v hw hp
  rw [hl] at ht
  have hr : (3:ℝ)<(supportDegree E v:ℝ) := by linarith
  exact_mod_cast hr

theorem fractional_support_rigid (E : Finset (Finset PLabel)) (w : Finset PLabel→ℝ)
    (hsize : ∀ A∈E,A.card=4) (hmeet : ∀ A∈E,∀ B∈E,(A∩B).Nonempty)
    (hw : ∀ A∈E,0<w A) (hl : ∀ v,load E w v≤1)
    (hW : 3<∑ A∈E,w A) (hactive : E.card ≤ (saturated E w).card) :
    E.card=13 ∧ ∀ v,supportDegree E v=4 := by
  classical
  have hw3 : ∀ A∈E,w A<1/3 := fun A hA =>
    supported_weight_lt_third E w A hA hsize (hmeet A hA) (fun B hB => le_of_lt (hw B hB)) hl hW
  let U := saturated E w
  change E.card ≤ U.card at hactive
  have hU (v : PLabel) (hv : v∈U) : 4≤supportDegree E v :=
    saturated_degree_ge_four E w v hw3 (mem_filter.mp hv).2
  have hinc := supportDegree_sum E hsize
  have hdeg : 4*U.card≤∑ v∈U,supportDegree E v := by
    simpa [Nat.mul_comm] using (sum_le_sum hU)
  have hsub : (∑ v∈U,supportDegree E v)≤∑ v : PLabel,supportDegree E v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hc : U.card=E.card := by omega
  have hused (v : PLabel) (hv : v∉U) : supportDegree E v=0 := by
    by_contra! hn
    have hpos : 0<supportDegree E v := by omega
    have hs : (∑ v∈U,supportDegree E v)+supportDegree E v≤∑ v : PLabel,supportDegree E v := by
      calc
        _ = supportDegree E v + ∑ j∈U,supportDegree E j := by ring
        _ = ∑ j∈insert v U,supportDegree E j := (sum_insert hv).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  have hzero (v : PLabel) (hv : v∉U) : load E w v=0 := by
    have hz := hused v hv
    unfold supportDegree at hz
    have he := card_eq_zero.mp hz
    unfold load
    rw [←sum_filter,he]
    simp
  have hload : (∑ v : PLabel,load E w v)=(U.card:ℝ) := by
    have hfun (v : PLabel) : load E w v=if v∈U then 1 else 0 := by
      by_cases hv : v∈U
      · simp [hv,(mem_filter.mp hv).2]
      · simp [hv,hzero v hv]
    simp_rw [hfun,←sum_filter]
    have hf : (univ.filter (fun v : PLabel => v∈U))=U := by ext v; simp
    rw [hf]
    simp
  have ht := load_sum E w hsize
  rw [hload] at ht
  have hu : U.card≤13 := by
    have hc := card_le_card (subset_univ U)
    simpa using hc
  have hr : (12:ℝ)<(U.card:ℝ) := by linarith
  have h12 : 12<U.card := by exact_mod_cast hr
  have h13 : U.card=13 := by omega
  have hfull : U=(univ : Finset PLabel) := eq_of_subset_of_card_le (subset_univ _) (by simpa [h13])
  have hE13 : E.card=13 := hc.symm.trans h13
  refine ⟨hE13, ?_⟩
  intro v
  have hv : v∈U := by simp [hfull]
  have hlow := hU v hv
  by_contra! hn
  have hlt : (∑ v : PLabel,(4:Nat)) < ∑ v : PLabel,supportDegree E v :=
    sum_lt_sum (fun j _ => hU j (by simp [hfull])) ⟨v,mem_univ _,by omega⟩
  simp [hinc,hE13] at hlt

#print axioms supportDegree_sum
#print axioms fractional_support_rigid
end DotLean001
