import DotLean003.StrictMatchingSelected

open Finset
open scoped BigOperators
namespace DotLean003.Strict
set_option autoImplicit false
variable {PLabel : Type*} [Fintype PLabel] [DecidableEq PLabel]
variable {α : Type*} [DecidableEq α]

theorem omission_margin (q X : ℕ) (hq : 4≤q)
    (h4 : q=4 → X≤3) (h5 : q=5 → X≤2) (h6 : 6≤q → X≤1) :
    X≤3 ∧ 2+2*X<q*(q-1) := by
  by_cases hq6 : 6≤q
  · have hX := h6 hq6
    have hmul : 6*5≤q*(q-1) := Nat.mul_le_mul hq6 (by omega)
    omega
  · have hh : q=4 ∨ q=5 := by omega
    rcases hh with rfl | rfl
    · have := h4 rfl
      omega
    · have := h5 rfl
      omega

theorem selected_are_long (q X : ℕ) (hq : 4≤q) (hXcap : X≤3)
    (S : Finset α) (sig : α→Finset PLabel)
    (hlabels : Fintype.card PLabel=q^2+q+1)
    (hX : (∑ z∈S,(Fintype.card PLabel-(sig z).card))≤X) :
    ∀ z∈S,q+1<(sig z).card := by
  intro z hz
  have hs : Fintype.card PLabel-(sig z).card≤∑ a∈S,(Fintype.card PLabel-(sig a).card) :=
    single_le_sum (f:=fun a : α => Fintype.card PLabel-(sig a).card) (fun a _=>Nat.zero_le _) hz
  have hq2 : 16≤q^2 := by simpa [pow_two] using Nat.mul_le_mul hq hq
  have hsX : Fintype.card PLabel-(sig z).card≤X := hs.trans hX
  rw [hlabels] at hsX
  omega

theorem concentrated_signatures_recover_plane (q K X : ℕ) (hq : 4≤q)
    (O S : Finset α) (sig : α→Finset PLabel)
    (hlabels : Fintype.card PLabel=q^2+q+1)
    (hK : K=q*(q^2+q+1)+1)
    (hOcard : O.card=q*K-2)
    (hSO : S⊆O) (hScard : S.card=q-1)
    (hsize : ∀ z∈O,q+1≤(sig z).card)
    (hOdeg : ∀ v,occDegree O sig v=K-2)
    (htail : (∑ z∈O\S,((sig z).card-(q+1)))≤q+1+X)
    (hX : (∑ z∈S,(Fintype.card PLabel-(sig z).card))≤X)
    (h4 : q=4 → X≤3) (h5 : q=5 → X≤2) (h6 : 6≤q → X≤1)
    (hmeet : ∀ a∈O,∀ b∈O,a≠b → (sig a∩sig b).Nonempty) :
    ∃ plane : DotLean002.Plane q PLabel,
      plane.lines=(shortOccurrences O sig q).image sig ∧
      ∀ z∈O, ∀ L∈plane.lines,(sig z∩L).Nonempty := by
  obtain ⟨hcap,hmargin⟩ := omission_margin q X hq h4 h5 h6
  have hS := selected_are_long q X hq hcap S sig hlabels hX
  exact selected_signatures_recover_plane q K X hq O S sig hlabels hK hOcard hSO hScard
    hS hsize hOdeg htail hX hmargin hmeet

#print axioms concentrated_signatures_recover_plane
end DotLean003.Strict
