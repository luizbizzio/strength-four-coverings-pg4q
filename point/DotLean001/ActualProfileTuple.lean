import DotLean001.ActualProfileCounts
open Finset
namespace DotLean001

-- A permutation of the projected values can be lifted to a permutation
-- of the original occurrences, retaining duplicates with multiplicity.
theorem mapped_perm_lift {α β : Type*} (f : α→β) {u v : List β}
    (h : u.Perm v) : ∀ l : List α, l.map f=u →
      ∃ l' : List α, l'.Perm l ∧ l'.map f=v := by
  induction h with
  | nil =>
    intro l he
    cases l with
    | nil => exact ⟨[],List.Perm.refl _,rfl⟩
    | cons a l => simp at he
  | cons a h ih =>
    intro l he
    cases l with
    | nil => simp at he
    | cons x l =>
      simp only [List.map_cons,List.cons.injEq] at he
      obtain ⟨l',hp,hm⟩ := ih l he.2
      exact ⟨x::l',List.Perm.cons x hp,by simp [he.1,hm]⟩
  | swap a b r =>
    intro l he
    cases l with
    | nil => simp at he
    | cons x l =>
      cases l with
      | nil => simp at he
      | cons y l =>
        simp only [List.map_cons,List.cons.injEq] at he
        exact ⟨y::x::l,(by first | exact List.Perm.swap y x l | exact List.Perm.swap x y l),by simp [he.1,he.2.1,he.2.2]⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    intro l he
    obtain ⟨l',hperm,hm⟩ := ih₁ l he
    obtain ⟨l'',hperm',hm'⟩ := ih₂ l' hm
    exact ⟨l'',hperm'.trans hperm,hm'⟩

theorem actual_profile_ordered_occurrences (B : Family b) (S : Finset Point) :
    ∃ l : List Point, l.Perm (positiveSignaturePoints B S).toList ∧
      l.map (signatureExcess B S)=actualTightProfile B S := by
  classical
  let T := positiveSignaturePoints B S
  let L := T.toList.map (signatureExcess B S)
  let cmp := fun a b : Nat => decide (b≤a)
  change ∃ l : List Point,l.Perm T.toList ∧ l.map (signatureExcess B S)=L.mergeSort cmp
  exact mapped_perm_lift (signatureExcess B S) (List.mergeSort_perm L cmp).symm T.toList rfl

theorem actual_four_occurrences (B : Family b) (S : Finset Point)
    (a c d f : Nat) (hp : actualTightProfile B S=[a,c,d,f]) :
    ∃ x y z w : Point,
      [x,y,z,w].Perm (positiveSignaturePoints B S).toList ∧
      [signatureExcess B S x,signatureExcess B S y,signatureExcess B S z,signatureExcess B S w]=[a,c,d,f] := by
  obtain ⟨l,hl,hq⟩ := actual_profile_ordered_occurrences B S
  rw [hp] at hq
  cases l with
  | nil => simp at hq
  | cons x l =>
    cases l with
    | nil => simp at hq
    | cons y l =>
      cases l with
      | nil => simp at hq
      | cons z l =>
        cases l with
        | nil => simp at hq
        | cons w l =>
          cases l with
          | nil => exact ⟨x,y,z,w,hl,hq⟩
          | cons k l => simp at hq

#print axioms mapped_perm_lift
#print axioms actual_four_occurrences
end DotLean001
