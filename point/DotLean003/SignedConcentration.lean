import Mathlib
open Finset
open scoped BigOperators
namespace DotLean003.Concentration
variable {α : Type*} [DecidableEq α]

def P (q X : ℤ) : ℤ := (q+1)^2+(q+1-q^2)*X+X^2

theorem square_sum_bound (S : Finset α) (f : α → ℤ) (hf : ∀ i∈S, 0≤f i) :
    (∑ i∈S,(f i)^2) ≤ (∑ i∈S,f i)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have hS : ∀ i∈S, 0≤f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hx := ih hS
    have ht : 0≤∑ i∈S,f i := sum_nonneg hS
    have hh := mul_nonneg (hf a (mem_insert_self a S)) ht
    nlinarith only [hx,hh]

theorem exists_top_selection (U : Finset α) (g : α → ℤ) (n : ℕ) (hn : n ≤ U.card) :
    ∃ S : Finset α, S ⊆ U ∧ S.card=n ∧
      ∀ i∈S, ∀ j∈U\S, g j ≤ g i := by
  induction n generalizing U with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ n ih =>
    have hU : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,ha,hamax⟩ := exists_max_image U g hU
    have he : n ≤ (U.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨S,hsub,hcard,hmax⟩ := ih (U.erase a) he
    have has : a∉S := by
      intro h
      exact (mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert a S,?_,by rw [card_insert_of_not_mem has,hcard],?_⟩
    · exact insert_subset_iff.mpr ⟨ha,subset_trans hsub (erase_subset _ _)⟩
    · intro i hi j hj
      have hjU := (mem_sdiff.mp hj).1
      have hjn := (mem_sdiff.mp hj).2
      have hjnA : j≠a := by intro h; subst j; exact hjn (mem_insert_self a S)
      have hjnS : j∉S := fun hs => hjn (mem_insert_of_mem hs)
      rcases mem_insert.mp hi with rfl|hi
      · exact hamax j hjU
      · exact hmax i hi j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hjnA,hjU⟩,hjnS⟩)

theorem P_between_neg (q a b x : ℤ) (hab : a<b) (hax : a≤x) (hxb : x≤b)
    (ha : P q a<0) (hb : P q b<0) : P q x<0 := by
  rcases eq_or_lt_of_le hax with h|h
  · simpa [←h] using ha
  rcases eq_or_lt_of_le hxb with h'|h'
  · simpa [h'] using hb
  have he : (b-a)*P q x =
      (b-x)*P q a+(x-a)*P q b-(b-a)*(x-a)*(b-x) := by unfold P; ring
  have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr h') ha
  have h2 := mul_neg_of_pos_of_neg (sub_pos.mpr h) hb
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hab))
      (sub_nonneg.mpr hax)) (sub_nonneg.mpr hxb)
  have hprod : (b-a)*P q x<0 := by rw [he]; linarith only [h1,h2,h3]
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr (le_of_lt hab)) hn)) hprod

theorem P_at_qadd2_neg {q : ℤ} (hq : 4≤q) : P q (q+2)<0 := by
  have h0 := mul_nonneg (show 0≤q-4 by omega) (show 0≤q+2 by omega)
  have h1 : 0<q^2-2*q-7 := by nlinarith only [h0]
  have h2 := mul_pos (show 0<q+1 by omega) h1
  unfold P
  nlinarith only [h2]

theorem P_at4_neg {q : ℤ} (hq : 4≤q) : P q 4<0 := by
  have h0 := mul_nonneg (show 0≤q-4 by omega) (show 0≤q+2 by omega)
  unfold P
  nlinarith only [h0]

theorem P_at3_neg {q : ℤ} (hq : 5≤q) : P q 3<0 := by
  have h0 := mul_nonneg (show 0≤q-5 by omega) (show 0≤2*q+5 by omega)
  unfold P
  nlinarith only [h0]

theorem P_at2_neg {q : ℤ} (hq : 6≤q) : P q 2<0 := by
  have h0 := mul_nonneg (show 0≤q-6 by omega) (show 0≤q+2 by omega)
  unfold P
  nlinarith only [h0]

theorem concentration_threshold {q X : ℤ}
    (hq : 4≤q) (hx : X≤q+2) (hP : 0≤P q X) :
    (q=4 → X≤3) ∧ (q=5 → X≤2) ∧ (6≤q → X≤1) := by
  have hlast := P_at_qadd2_neg hq
  refine ⟨?_,?_,?_⟩
  · intro hq4
    by_contra! hn
    have hs : 4≤X := by omega
    exact (not_lt_of_ge hP) (P_between_neg q 4 (q+2) X
      (by omega) hs hx (P_at4_neg hq) hlast)
  · intro hq5
    by_contra! hn
    have hs : 3≤X := by omega
    exact (not_lt_of_ge hP) (P_between_neg q 3 (q+2) X
      (by omega) hs hx (P_at3_neg (by omega)) hlast)
  · intro hq6
    by_contra! hn
    have hs : 2≤X := by omega
    exact (not_lt_of_ge hP) (P_between_neg q 2 (q+2) X
      (by omega) hs hx (P_at2_neg hq6) hlast)

/-- Concentration of the q-1 largest excesses of an arbitrary tight link,
from its two moments and the pointwise signature-size bounds. -/
theorem concentration_bounds (q : ℤ) (hq : 4 ≤ q)
    (U S : Finset α) (hsub : S ⊆ U) (hs : (S.card:ℤ)=q-1)
    (g : α → ℤ) (hg : ∀ i∈U, 0≤g i ∧ g i≤q^2)
    (htotal : (∑ i∈U,g i)=(q-1)*q^2+q+1)
    (hsecond : (q-1)*q^4-(q+1)^2 ≤ ∑ i∈U,(g i)^2)
    (hmax : ∀ i∈S, ∀ j∈U\S, g j≤g i)
    (X : ℤ) (hX : (∑ i∈S,(q^2-g i))=X) :
    0≤X ∧ X≤q+2 ∧ 0≤P q X ∧
    (q=4 → X≤3) ∧ (q=5 → X≤2) ∧ (6≤q → X≤1) ∧
    (X=3 → ∃ i∈S, q^2-g i=3) := by
  classical
  let Q := q^2
  let l := q+1
  have hQ : 0<Q := sq_pos_of_ne_zero (by omega : q≠0)
  have hl : 0<l := by omega
  have hn : ∀ i∈S, 0≤Q-g i := fun i hi => sub_nonneg.mpr (hg i (hsub hi)).2
  have hxnon : 0≤X := by rw [←hX]; exact sum_nonneg hn
  have htop1 : (∑ i∈S,g i)=(q-1)*Q-X := by
    have hh := hX
    change (∑ i∈S,(Q-g i))=X at hh
    rw [sum_sub_distrib] at hh
    simp [nsmul_eq_mul,hs] at hh
    linarith only [hh]
  have htail1 : (∑ i∈U\S,g i)=l+X := by
    have hsplit := sum_sdiff (f:=g) hsub
    have htotal' : (∑ i∈U,g i)=(q-1)*Q+l := by
      simpa only [Q,l,add_assoc] using htotal
    rw [htop1,htotal'] at hsplit
    linarith only [hsplit]
  have hsnon : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,hamin⟩ := exists_min_image S g hsnon
  let c := g a
  have hc : 0≤c ∧ c≤Q := hg a (hsub ha)
  have hloss : ∀ i∈S, (g i)^2 ≤ Q^2-(Q+c)*(Q-g i) := by
    intro i hi
    have h0 := mul_nonneg (hn i hi) (sub_nonneg.mpr (hamin i hi))
    dsimp [c] at *
    nlinarith only [h0]
  have htbound : (∑ i∈S,(g i)^2) ≤ (q-1)*Q^2-(Q+c)*X := by
    calc
      _ ≤ ∑ i∈S,(Q^2-(Q+c)*(Q-g i)) := sum_le_sum hloss
      _ = _ := by
        rw [sum_sub_distrib,←mul_sum]
        rw [show (∑ i∈S,(Q-g i))=X from hX]
        simp [nsmul_eq_mul,hs]
  have htlt : (∑ j∈U\S,(g j)^2)≤c*(l+X) := by
    calc
      _ ≤ ∑ j∈U\S,c*g j := by
        apply sum_le_sum
        intro j hj
        have h0 := mul_nonneg (hg j (mem_sdiff.mp hj).1).1
          (sub_nonneg.mpr (hmax a ha j hj))
        dsimp [c] at *
        nlinarith only [h0]
      _ = _ := by rw [←mul_sum,htail1]
  have hsplit2 := sum_sdiff (f:=fun i => (g i)^2) hsub
  have hsecondQ : (q-1)*Q^2-l^2 ≤ ∑ i∈U,(g i)^2 := by
    dsimp [Q,l]
    convert hsecond using 1 <;> ring
  have hxineq : Q*X ≤ c*l+l^2 := by
    nlinarith only [htbound,htlt,hsplit2,hsecondQ]
  have hc2 := mul_le_mul_of_nonneg_right hc.2 (le_of_lt hl)
  have hql : l^2 < 2*Q := by
    have h0 := mul_nonneg (show 0≤q-4 by omega) (show 0≤q+2 by omega)
    dsimp [Q,l]
    nlinarith only [h0]
  have hxup : X≤q+2 := by
    apply le_of_not_gt
    intro hlt
    have hge : q+3≤X := by omega
    have hLower : Q*l+2*Q≤Q*X := by
      calc
        _ = Q*(q+3) := by dsimp [l]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hge (le_of_lt hQ)
    have hUpper : c*l+l^2<Q*l+2*Q := add_lt_add_of_le_of_lt hc2 hql
    exact (not_lt_of_ge (hLower.trans hxineq)) hUpper
  have hXQ : (∑ i∈S,(Q-g i))=X := hX
  have htop2 : (∑ i∈S,(g i)^2) =
      (q-1)*Q^2-2*Q*X+∑ i∈S,(Q-g i)^2 := by
    have he (i : α) : (g i)^2 = Q^2-2*Q*(Q-g i)+(Q-g i)^2 := by ring
    have hh : (∑ i∈S,(g i)^2) = ∑ i∈S,(Q^2-2*Q*(Q-g i)+(Q-g i)^2) :=
      sum_congr rfl (fun i _ => he i)
    have hlin : (∑ i∈S,2*Q*(Q-g i))=2*Q*X := by
      calc
        _ = (2*Q)*(∑ i∈S,(Q-g i)) := (mul_sum _ _ _).symm
        _ = _ := congrArg (fun y : ℤ=>(2*Q)*y) hXQ
    rw [hh,sum_add_distrib,sum_sub_distrib,hlin]
    simp [hs,nsmul_eq_mul]
  have htSq : (∑ i∈S,(Q-g i)^2)≤X^2 := by
    calc
      _ ≤ (∑ i∈S,(Q-g i))^2 := square_sum_bound S (fun i=>Q-g i) hn
      _ = _ := congrArg (fun y : ℤ=>y^2) hXQ
  have htailSq := square_sum_bound (U\S) g
      (fun i hi => (hg i (mem_sdiff.mp hi).1).1)
  rw [htail1] at htailSq
  have hP : 0≤P q X := by
    dsimp [l,Q] at *
    unfold P
    nlinarith only [htop2,htSq,htailSq,hsplit2,hsecondQ]
  obtain ⟨h4,h5,h6⟩ := concentration_threshold hq hxup hP
  refine ⟨hxnon,hxup,hP,h4,h5,h6,?_⟩
  intro hx3
  have hq4 : q=4 := by
    rcases lt_or_ge q 6 with hL|hG
    · rcases (show q=4 ∨ q=5 by omega) with hq4|hq5
      · exact hq4
      · have hXle := h5 hq5
        omega
    · have hXle := h6 hG
      omega
  apply Classical.byContradiction
  intro hh
  have hcap (i : α) (hi : i∈S) : Q-g i≤2 := by
    have hsmall : Q-g i≤∑ i∈S,(Q-g i) := single_le_sum (f:=fun i=>Q-g i) hn hi
    rw [hXQ] at hsmall
    have hne : Q-g i≠3 := by
      intro he
      exact hh ⟨i,hi,he⟩
    omega
  have hnew : (∑ i∈S,(Q-g i)^2)≤2*X := by
    calc
      _ ≤ ∑ i∈S,2*(Q-g i) := by
        apply sum_le_sum
        intro i hi
        have h0 := mul_nonneg (hn i hi) (sub_nonneg.mpr (hcap i hi))
        nlinarith only [h0]
      _ = _ := by
        calc
          _ = 2*(∑ i∈S,(Q-g i)) := (mul_sum _ _ _).symm
          _ = _ := congrArg (fun y : ℤ=>2*y) hXQ
  dsimp [Q,l] at htop2 htailSq hsecondQ hnew
  norm_num [hq4,hx3] at htop2 htailSq hsecondQ hnew
  linarith only [htop2,htailSq,hsecondQ,hnew,hsplit2]

#print axioms exists_top_selection
#print axioms concentration_bounds
end DotLean003.Concentration
