import DotLean003.StrictMatchingOccurrences

open Finset
open scoped BigOperators
namespace DotLean003.Strict
set_option autoImplicit false
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]
variable {α : Type*} [DecidableEq α]

def occDegree (M : Finset α) (sig : α→Finset PLabel) (v : PLabel) : ℕ :=
  (M.filter (fun z => v∈sig z)).card

def overload (M : Finset α) (sig : α→Finset PLabel) (b : ℕ) : ℕ :=
  ∑ v : PLabel, (occDegree M sig v - b)

theorem occDegree_mono {M N : Finset α} (hsub : M⊆N)
    (sig : α→Finset PLabel) (v : PLabel) : occDegree M sig v≤occDegree N sig v := by
  unfold occDegree
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨hsub (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

theorem occDegree_erase (M : Finset α) (sig : α→Finset PLabel) (v : PLabel)
    (z : α) (hz : z∈M) (hv : v∈sig z) :
    occDegree (M.erase z) sig v+1=occDegree M sig v := by
  have he : (M.erase z).filter (fun a => v∈sig a) = (M.filter (fun a => v∈sig a)).erase z := by
    ext a
    simp only [mem_filter,mem_erase]
    tauto
  unfold occDegree
  rw [he,card_erase_of_mem (mem_filter.mpr ⟨hz,hv⟩)]
  have hpos : 0<(M.filter (fun a=>v∈sig a)).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hv⟩⟩
  omega

-- Greedy deletion by strong induction on total excess degree.
-- Every deletion addresses one actually overfull label and cannot increase other loads.
theorem trim_occurrences (M : Finset α) (sig : α→Finset PLabel) (b : ℕ) :
    ∃ T⊆M, M.card≤T.card+overload M sig b ∧ ∀ v,occDegree T sig v≤b := by
  classical
  suffices H : ∀ n (U : Finset α), overload U sig b=n →
      ∃ T⊆U, U.card≤T.card+overload U sig b ∧ ∀ v,occDegree T sig v≤b by
    exact H _ M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU
    by_cases hh : ∀ v,occDegree U sig v≤b
    · exact ⟨U,Subset.rfl,by omega,hh⟩
    push_neg at hh
    obtain ⟨v,hv⟩ := hh
    have hp : 0<(U.filter (fun z=>v∈sig z)).card := by
      change 0<occDegree U sig v
      omega
    obtain ⟨z,hz⟩ := card_pos.mp hp
    let V := U.erase z
    have hVU : V⊆U := erase_subset _ _
    have hdom (a : PLabel) : occDegree V sig a-b≤occDegree U sig a-b :=
      Nat.sub_le_sub_right (occDegree_mono hVU sig a) b
    have hstrict : occDegree V sig v-b<occDegree U sig v-b := by
      have h := occDegree_erase U sig v z (mem_filter.mp hz).1 (mem_filter.mp hz).2
      change occDegree V sig v+1=occDegree U sig v at h
      omega
    have hlt : overload V sig b<overload U sig b := by
      unfold overload
      exact sum_lt_sum (fun a _ => hdom a) ⟨v,mem_univ _,hstrict⟩
    have hlt' : overload V sig b<n := hU ▸ hlt
    obtain ⟨T,hTV,hTC,hd⟩ := ih _ hlt' V rfl
    have hcard : V.card+1=U.card := by
      dsimp [V]
      rw [card_erase_of_mem (mem_filter.mp hz).1]
      have hpos : 0<U.card := card_pos.mpr ⟨z,(mem_filter.mp hz).1⟩
      omega
    refine ⟨T,hTV.trans hVU,?_,hd⟩
    omega

theorem trimmed_strict_weight (q b X : ℕ)
    (M : Finset α) (sig : α→Finset PLabel)
    (hb : 0<b) (hsur : q*b+X<M.card) (hload : overload M sig b≤X) :
    ∃ w : Finset PLabel→ℝ,
      (∀ A∈M.image sig,0≤w A) ∧
      (∀ v,load (M.image sig) w v≤1) ∧
      (q:ℝ)<∑ A∈M.image sig,w A := by
  obtain ⟨T,hTM,hcard,hdeg⟩ := trim_occurrences M sig b
  have hcount : q*b<T.card := by omega
  have h := fractional_matching_from_occurrences q T sig b hb hdeg hcount
  exact fractional_matching_extend q (M.image sig) (T.image sig) (image_subset_image hTM) h

#print axioms trim_occurrences
#print axioms trimmed_strict_weight
end DotLean003.Strict
