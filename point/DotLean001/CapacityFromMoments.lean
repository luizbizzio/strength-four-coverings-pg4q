import DotLean001.CauchyFinite
import DotLean001.CapacityAnalytic
open Finset
open scoped BigOperators
namespace DotLean001
variable {α : Type*} [DecidableEq α]

theorem capacity_from_moments (s : Finset α) (g : α→ℝ) (D M h : ℝ)
    (hs : s.card=118) (hD : (∑ z∈s,g z)=D)
    (hM : (∑ z∈s,(g z)^2)≤M)
    (hg : ∀ z∈s,0≤g z)
    (hmean : D<118*h) :
    let n : ℝ := ((s.filter (fun z => h≤g z)).card : ℝ)
    n*h≤D ∧ n<118 ∧ n*h^2*(118-n)+(D-n*h)^2≤M*(118-n) := by
  classical
  let A := s.filter (fun z => h≤g z)
  let B := s \ A
  let n : ℝ := A.card
  let L : ℝ := ∑ z∈A,g z
  let U : ℝ := ∑ z∈A,(g z)^2
  let V : ℝ := ∑ z∈B,(g z)^2
  have hAs : A⊆s := filter_subset _ _
  have hBs : B⊆s := sdiff_subset
  have hL : n*h≤L := by
    have hsum : (∑ z∈A,h)≤∑ z∈A,g z := sum_le_sum (fun z hz => (mem_filter.mp hz).2)
    simpa [n,L,nsmul_eq_mul] using hsum
  have hpart : (∑ z∈B,g z)+L=D := by
    unfold B L
    rw [sum_sdiff hAs,hD]
  have hrem : 0≤∑ z∈B,g z := sum_nonneg (fun z hz => hg z (hBs hz))
  have hLD : L≤D := by linarith
  have hn0 : 0≤n := by positivity
  have hnle : n≤118 := by
    have hh := card_le_card hAs
    rw [hs] at hh
    change (A.card : ℝ) ≤ 118
    exact_mod_cast hh
  have hnlt : n<118 := lt_of_le_of_ne hnle (by
    intro he
    rw [he] at hL
    linarith)
  have hB : (B.card:ℝ)=118-n := by
    unfold B n
    rw [card_sdiff hAs,hs,Nat.cast_sub (by rw [←hs]; exact card_le_card hAs)]
    norm_num
  have hUV : U+V≤M := by
    unfold U V B
    rw [add_comm,sum_sdiff hAs]
    exact hM
  change n*h≤D ∧ n<118 ∧ n*h^2*(118-n)+(D-n*h)^2≤M*(118-n)
  refine ⟨hL.trans hLD,hnlt,?_⟩
  by_cases hn : n=0
  · have hc := finite_cauchy_squares s g
    rw [hD,hs] at hc
    norm_num at hc
    rw [hn]
    norm_num
    linarith
  · have hpos : 0<n := lt_of_le_of_ne hn0 (Ne.symm hn)
    have h1 : L^2≤n*U := finite_cauchy_squares A g
    have h2 := finite_cauchy_squares B g
    rw [hB] at h2
    have hBs' : ∑ z∈B,g z=D-L := by linarith
    rw [hBs'] at h2
    change (D-L)^2≤(118-n)*V at h2
    have hcs1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hnle)
    have hcs2 := mul_le_mul_of_nonneg_left h2 hn0
    have hcs3 := mul_le_mul_of_nonneg_left hUV (mul_nonneg hn0 (sub_nonneg.mpr hnle))
    have hcs : (118-n)*L^2+n*(D-L)^2≤n*(118-n)*M := by nlinarith only [hcs1,hcs2,hcs3]
    exact capacity_monotone n D M h L hpos hnlt hmean.le hL hcs

#print axioms capacity_from_moments
end DotLean001
