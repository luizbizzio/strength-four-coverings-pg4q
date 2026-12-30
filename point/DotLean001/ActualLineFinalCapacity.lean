import DotLean001.ActualLineFinalCounts
open Finset
open scoped BigOperators
namespace DotLean001

def actualCoreFamily (B : Family b) : Finset (Finset (Fin b)) :=
  (tightPointPairs B).image (through B)

theorem final_core_family_member (B : Family 120)
    (hcore : ∀ P∈tightPointPairs B,actualTightProfile B P∈coreProfiles)
    (Q : Finset (Fin 120)) (hQ : Q∈actualCoreFamily B) :
    IsActualCore B Q := by
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hQ
  have hPc : P.card=2 := (mem_powersetCard.mp (mem_filter.mp hP).1).2
  exact ⟨P,hPc,rfl,(mem_filter.mp hP).2,hcore P hP⟩

theorem final_core_family_bound (B : Family 120) (h : IsCovering B)
    (hone : ∀ P∈positivePointPairs B,(through B P).card=14)
    (hcore : ∀ P∈tightPointPairs B,actualTightProfile B P∈coreProfiles) :
    (actualCoreFamily B).card≤780 := by
  classical
  let F := actualCoreFamily B
  have hchoose (Q : ↥F) :
      ∃ P : Finset Point,P∈positivePointPairs B ∧ P⊆commonCorePoints B Q.val := by
    have hQ := final_core_family_member B hcore Q.val Q.property
    obtain ⟨P,hc,hsub,hpos⟩ := actual_core_positive_pair B h Q.val hQ
    have hP : P∈pointPairSet := mem_powersetCard.mpr ⟨subset_univ _,hc⟩
    exact ⟨P,mem_filter.mpr ⟨hP,hpos⟩,hsub⟩
  let f : ↥F → Finset Point := fun Q=>Classical.choose (hchoose Q)
  have hf (Q : ↥F) : f Q∈positivePointPairs B ∧ f Q⊆commonCorePoints B Q.val :=
      Classical.choose_spec (hchoose Q)
  have hinj : Function.Injective f := by
    intro Q R he
    apply Subtype.ext
    have hQ := final_core_family_member B hcore Q.val Q.property
    have hR := final_core_family_member B hcore R.val R.property
    exact actual_two_cores_excess_le_five B h Q.val R.val hQ hR (f Q)
      (hf Q).2 (by rw [he]; exact (hf R).2) (by rw [hone _ (hf Q).1]; decide)
  have hsub : F.attach.image f⊆positivePointPairs B := by
    intro P hp
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hp
    exact (hf Q).1
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hinj,card_attach,final_positive_count B h hone] at hcard
  exact hcard

theorem final_tight_fiber_card (B : Family 120) (h : IsCovering B)
    (hcore : ∀ P∈tightPointPairs B,actualTightProfile B P∈coreProfiles)
    (Q : Finset (Fin 120)) (hQ : Q∈actualCoreFamily B) :
    ((tightPointPairs B).filter (fun P=>through B P=Q)).card≤5 := by
  have hQ' := final_core_family_member B hcore Q hQ
  let C := commonCorePoints B Q
  let T := C.powersetCard 2
  have hc : C.card=4 := (actual_core_card B Q hQ').2
  have ht : T.card=6 := by
    rw [show T.card=Nat.choose C.card 2 by rw [show T=C.powersetCard 2 by rfl,card_powersetCard],hc]
    decide
  obtain ⟨P,hPc,hPS,hPpos⟩ := actual_core_positive_pair B h Q hQ'
  have hPT : P∈T := mem_powersetCard.mpr ⟨hPS,hPc⟩
  have hsub : (tightPointPairs B).filter (fun P=>through B P=Q) ⊆ T.erase P := by
    intro S hS
    obtain ⟨hs,he⟩ := mem_filter.mp hS
    have hSc : S.card=2 := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    have hSt : (through B S).card=13 := (mem_filter.mp hs).2
    apply mem_erase.mpr
    refine ⟨?_,?_⟩
    · intro hh
      subst S
      omega
    · apply mem_powersetCard.mpr
      refine ⟨?_,hSc⟩
      intro z hz
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro i hi
      rw [←he] at hi
      exact (mem_filter.mp hi).2 hz
  have hh := card_le_card hsub
  rwa [card_erase_of_mem hPT,ht] at hh

theorem final_capacity_contradiction (B : Family 120) (h : IsCovering B)
    (hone : ∀ P∈positivePointPairs B,(through B P).card=14)
    (hcore : ∀ P∈tightPointPairs B,actualTightProfile B P∈coreProfiles) : False := by
  let F := actualCoreFamily B
  let M := fun Q : Finset (Fin 120) => (tightPointPairs B).filter (fun P=>through B P=Q)
  have hpart : F.biUnion M=tightPointPairs B := by
    ext P
    constructor
    · intro hp
      obtain ⟨Q,hQ,hP⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hP).1
    · intro hp
      exact mem_biUnion.mpr ⟨through B P,mem_image.mpr ⟨P,hp,rfl⟩, mem_filter.mpr ⟨hp,rfl⟩⟩
  have hd : (↑F : Set (Finset (Fin 120))).PairwiseDisjoint M := by
    intro Q hQ R hR hne
    simp only [Function.onFun,disjoint_left]
    intro P hP hR'
    exact hne ((mem_filter.mp hP).2.symm.trans (mem_filter.mp hR').2)
  have hcard := congrArg Finset.card hpart
  rw [card_biUnion hd,final_tight_count B h hone] at hcard
  have hsum : ∑ Q∈F,(M Q).card≤∑ _Q∈F,(5:Nat) :=
    sum_le_sum (fun Q hQ=>final_tight_fiber_card B h hcore Q hQ)
  rw [hcard,sum_const] at hsum
  have hcap : 6360 ≤ F.card * 5 := by
    simpa [nsmul_eq_mul] using hsum
  have hF := final_core_family_bound B h hone hcore
  change F.card≤780 at hF
  have hm : F.card * 5 ≤ 780 * 5 := Nat.mul_le_mul_right 5 hF
  omega
#print axioms final_capacity_contradiction
end DotLean001
