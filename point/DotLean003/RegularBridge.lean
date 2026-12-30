import DotLean003.Regularity
import DotLean003.SignedLinkMoments

open Finset
open scoped BigOperators
namespace DotLean003

open DotLean002

/-- Every square covering has the regular properties used in the spectral
argument, by the three verified extension-counting steps. -/
theorem square_regular {q : ℕ} (hq : 4≤q)
    (B : Spectral.Family q) (hc : Covers (v q) (k q) 4 (v q) B) :
    Spectral.Regular q B := by
  refine ⟨hc.1,fun x=>regular_at_v (by omega) hc le_rfl x,?_⟩
  intro x y hxy
  exact pair_min (by omega) hc {x,y} (by simp [hxy])

theorem square_triple_min {q : ℕ} (hq : 4≤q)
    (B : Spectral.Family q) (hc : Covers (v q) (k q) 4 (v q) B)
    (S : Finset (Spectral.Pt q)) (hs : S.card=2)
    (z : Spectral.Pt q) (hz : z∈univ\S) :
    q+1≤(Signed.linkSignature B S z).card := by
  unfold Signed.linkSignature
  exact triple_min (by omega) hc _ (by rw [card_insert_of_not_mem (mem_sdiff.mp hz).2,hs])

theorem labelSet_eq_through {q : ℕ}
    (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) :
    (univ.filter fun i=>S⊆B i)=through B S := rfl

#print axioms square_regular
#print axioms square_triple_min
end DotLean003
