import DotLean001.KeyCompression
open Finset
namespace DotLean001

def ternaryCode : List Int → Nat
  | [] => 0
  | a::as => a.toNat+3*ternaryCode as

theorem ternaryCode_inj (xs ys : List Int) (hlen : xs.length=ys.length)
    (hx : ∀ a ∈ xs, 0≤a ∧ a<3) (hy : ∀ a ∈ ys, 0≤a ∧ a<3)
    (he : ternaryCode xs=ternaryCode ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have hat : a.toNat < 3 := by omega
      have hbt : b.toNat < 3 := by omega
      simp only [ternaryCode] at he
      have he1 : a.toNat=b.toNat := by omega
      have he2 : ternaryCode as=ternaryCode bs := by omega
      have hab : a=b := by omega
      have hlen' : as.length=bs.length := by simpa using hlen
      have ht : as=bs := ih bs hlen' (fun x hx' => hx x (by simp [hx'])) (fun x hy' => hy x (by simp [hy'])) he2
      rw [hab,ht]

theorem typedKey_length (S : Sig) : (typedKey S).length=orderedPlane.length := by simp [typedKey]
theorem typedTarget_length (pre : List Sig) : (typedTarget pre).length=orderedPlane.length := by simp [typedTarget]
theorem typedKey_digits (S : Sig) : ∀ a∈typedKey S, 0≤a ∧ a<3 := by
  intro a ha
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp ha
  omega
theorem typedTarget_digits (pre : List Sig) : ∀ a∈typedTarget pre, 0≤a ∧ a<3 := by
  intro a ha
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp ha
  omega

theorem coded_typed_index_exact (a b c d : Nat) :
    indexedSearch (typedPrefixes a b c) (typedChoices d) (ternaryCode ∘ typedKey)
      (ternaryCode ∘ prefixTarget) = typedIndexed a b c d := by
  unfold typedIndexed
  apply encoded_search_eq
  intro S hS p hp he
  exact ternaryCode_inj _ _ (by rw [typedKey_length,prefixTarget,typedTarget_length])
    (typedKey_digits S) (typedTarget_digits _) he

#print axioms ternaryCode_inj
#print axioms coded_typed_index_exact
end DotLean001
