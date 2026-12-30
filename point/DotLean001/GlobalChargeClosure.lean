import DotLean001.GlobalActual
import DotLean001.InvertibleIncidence
open Finset
open scoped BigOperators
namespace DotLean001
variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]
-- All quantities use the manuscript's ordered-pair scaling:
-- f,δ are integer deviations; d is double link deviation, J is twice positive charge.
def twiceTriR (z : ℤ) : ℝ := (z:ℝ)*((z:ℝ)-1)
theorem twiceTriR_nonneg (z : ℤ) : 0≤twiceTriR z := by
  unfold twiceTriR
  by_cases h : z≤0
  · apply mul_nonneg_of_nonpos_of_nonpos
    · exact_mod_cast h
    · have hh : (z:ℝ)≤0 := by exact_mod_cast h
      linarith
  · have hh : (1:ℤ)≤z := by omega
    have hh' : (1:ℝ)≤(z:ℝ) := by exact_mod_cast hh
    exact mul_nonneg (by linarith) (by linarith)

theorem twiceTriR_eq_zero (z : ℤ) (h : twiceTriR z=0) : z=0 ∨ z=1 := by
  unfold twiceTriR at h
  rcases mul_eq_zero.mp h with h0 | h1
  · left; exact_mod_cast h0
  · right; have he : (z:ℝ)=1 := by linarith
    exact_mod_cast he

theorem global_charge_equality_forces (ps : Finset P) (qs : Finset Q)
    (f : P→ℤ) (delta : Q→ℤ) (d J : P→ℝ)
    (hf : ∀ p∈ps,0≤f p)
    (hF : (∑ p∈ps,(f p:ℝ))=1560)
    (htrace : (∑ p∈ps,twiceTriR (f p))=∑ q∈qs,twiceTriR (delta q))
    (hglobal : (∑ p∈ps,d p)=182*1560+∑ q∈qs,(26+(delta q:ℝ))*twiceTriR (delta q))
    (halloc : (∑ p∈ps.filter (fun p=>f p=0),d p) ≤
        (∑ p∈ps.filter (fun p=>0<f p),J p)+∑ q∈qs,(34+(delta q:ℝ))*twiceTriR (delta q))
    (hcap : ∀ p∈ps,0<f p → d p+J p≤182*(f p:ℝ)-8*twiceTriR (f p))
    (hstrict : ∀ p∈ps,2≤f p → d p+J p<182*(f p:ℝ)-8*twiceTriR (f p)) :
    (∀ p∈ps,f p=0 ∨ f p=1) ∧ ∀ q∈qs,delta q=0 ∨ delta q=1 := by
  classical
  let T := ps.filter (fun p=>f p=0)
  let U := ps.filter (fun p=>0<f p)
  have hsplit (g : P→ℝ) : (∑ p∈T,g p)+(∑ p∈U,g p)=∑ p∈ps,g p := by
    have hc : ps.filter (fun p=>¬ f p=0)=U := by
      ext p
      simp only [mem_filter,U]
      constructor
      · rintro ⟨hp,he⟩; exact ⟨hp,by have := hf p hp; omega⟩
      · rintro ⟨hp,hp0⟩; exact ⟨hp,by omega⟩
    simpa [T,hc] using sum_filter_add_sum_filter_not (s:=ps) (p:=fun p=>f p=0) g
  have hzF : (∑ p∈T,(f p:ℝ))=0 := by
    apply sum_eq_zero
    intro p hp
    simp [(mem_filter.mp hp).2]
  have hzT : (∑ p∈T,twiceTriR (f p))=0 := by
    apply sum_eq_zero
    intro p hp
    simp [twiceTriR,(mem_filter.mp hp).2]
  have hF' := hsplit (fun p=>(f p:ℝ))
  rw [hzF,zero_add,hF] at hF'
  have ht' := hsplit (fun p=>twiceTriR (f p))
  rw [hzT,zero_add,htrace] at ht'
  have hR : (∑ p∈U,(182*(f p:ℝ)-8*twiceTriR (f p)))=
      182*1560-8*(∑ q∈qs,twiceTriR (delta q)) := by
    rw [sum_sub_distrib,←mul_sum,←mul_sum,hF',ht']
  have hQ : (∑ q∈qs,(34+(delta q:ℝ))*twiceTriR (delta q))=
      (∑ q∈qs,(26+(delta q:ℝ))*twiceTriR (delta q))+8*(∑ q∈qs,twiceTriR (delta q)) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    ring
  have hno : ∀ p∈ps,f p≤1 := by
    intro p hp
    by_contra! hh
    have hpU : p∈U := mem_filter.mpr ⟨hp,by omega⟩
    have hlim : (∑ x∈U,(d x+J x))<
        ∑ x∈U,(182*(f x:ℝ)-8*twiceTriR (f x)) :=
      sum_lt_sum (fun x hx=>hcap x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
        ⟨p,hpU,hstrict p hp (by omega)⟩
    rw [sum_add_distrib,hR] at hlim
    change (∑ p∈T,d p) ≤ (∑ p∈U,J p)+∑ q∈qs,(34+(delta q:ℝ))*twiceTriR (delta q) at halloc
    rw [hQ] at halloc
    have hd := hsplit d
    rw [hglobal] at hd
    linarith
  have hf01 : ∀ p∈ps,f p=0 ∨ f p=1 := fun p hp => by have h1:=hno p hp; have h0:=hf p hp; omega
  have hz : (∑ p∈ps,twiceTriR (f p))=0 := by
    apply sum_eq_zero
    intro p hp
    rcases hf01 p hp with h0|h1
    · simp [twiceTriR,h0]
    · simp [twiceTriR,h1]
  have hQ0 : (∑ q∈qs,twiceTriR (delta q))=0 := htrace.symm.trans hz
  refine ⟨hf01,?_⟩
  intro q hq
  apply twiceTriR_eq_zero
  have hh := single_le_sum (fun x _=>twiceTriR_nonneg (delta x)) hq
  rw [hQ0] at hh
  exact le_antisymm hh (twiceTriR_nonneg _)
#print axioms global_charge_equality_forces
end DotLean001
