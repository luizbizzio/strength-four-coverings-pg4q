import DotLean001.Covering
open Finset
open scoped BigOperators
namespace DotLean001
abbrev V := Fin 5 → ZMod 3
def dot (n v : V) : ZMod 3 := ∑ j, n j * v j

-- Pigeonhole argument: 243 possible normals, at most 81 evaluation vectors.
theorem orthogonal_to_four (S : Finset Point) (hs : S.card=4) (p : Point → V) :
    ∃ n : V, n ≠ 0 ∧ ∀ x ∈ S, dot n (p x)=0 := by
  classical
  let F : V → (↥S → ZMod 3) := fun n x => dot n (p x.val)
  have hdom : Fintype.card V = 243 := by norm_num [V, Fintype.card_fun]
  have hcod : Fintype.card (↥S → ZMod 3) = 81 := by
    rw [Fintype.card_fun, Fintype.card_coe, hs]
    decide
  have hni : ¬ Function.Injective F := by
    intro hi
    have hc := Fintype.card_le_of_injective F hi
    omega
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨a,b,he,hn⟩ := hni
  refine ⟨a-b, sub_ne_zero.mpr hn, ?_⟩
  intro x hx
  have hd : dot a (p x) = dot b (p x) := congrFun he ⟨x,hx⟩
  unfold dot at hd ⊢
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.mpr hd

theorem dot_neg (n v : V) : dot (-n) v = -dot n v := by
  simp [dot, neg_mul, sum_neg_distrib]

#print axioms orthogonal_to_four
#print axioms dot_neg
end DotLean001
