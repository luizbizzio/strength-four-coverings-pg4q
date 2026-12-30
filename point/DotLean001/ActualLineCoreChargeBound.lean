import DotLean001.ActualLineCorePairCount
open Finset
open scoped BigOperators
namespace DotLean001

theorem core_twice_charge_bound_all (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (hSpos : 13<(through B S).card)
    (F : Finset (Finset (Fin b)))
    (hF : ∀ Q∈F,IsActualCore B Q ∧ S⊆commonCorePoints B Q)
    (hN : (highSignaturePoints B S 9).card≤8)
    (charge : Finset (Fin b)→ℝ)
    (hcharge : ∀ Q∈F,charge Q≤26*(6-((corePositivePairs B Q).card:ℝ))/((corePositivePairs B Q).card:ℝ)) :
    (∑ Q∈F,charge Q)≤65*((highSignaturePoints B S 9).card:ℝ) := by
  classical
  let F0 := F.filter (fun Q=>(corePrivateVertices B Q S).card=0)
  let F1 := F\F0
  let P := highPrivateVertices B S
  let W := highSharedVertices B S
  have hF0sub : F0⊆F := filter_subset _ _
  have hF1sub : F1⊆F := sdiff_subset
  have hprivsub (Q : Finset (Fin b)) (hQ : Q∈F) : corePrivateVertices B Q S⊆P := by
    intro z hz
    obtain ⟨hzO,hzP⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨core_outside_vertices_high B Q (hF Q hQ).1 S (hF Q hQ).2 hzO,hzP⟩
  have hdis : (↑F1 : Set (Finset (Fin b))).PairwiseDisjoint (fun Q=>corePrivateVertices B Q S) := by
    intro Q hQ R hR hne
    simp only [Function.onFun,disjoint_left]
    intro z hzQ hzR
    exact hne (core_private_is_unique B Q R (hF Q (hF1sub hQ)).1 (hF R (hF1sub hR)).1 S
      (hF Q (hF1sub hQ)).2 (hF R (hF1sub hR)).2 z hzQ hzR)
  have hUnion : F1.biUnion (fun Q=>corePrivateVertices B Q S)⊆P := by
    intro z hz
    obtain ⟨Q,hQ,hzQ⟩ := mem_biUnion.mp hz
    exact hprivsub Q (hF1sub hQ) hzQ
  have hpc := card_le_card hUnion
  rw [card_biUnion hdis] at hpc
  have hpcharge : (∑ Q∈F1,charge Q)≤65*(P.card:ℝ) := by
    have hh : (∑ Q∈F1,charge Q)≤∑ Q∈F1,65*((corePrivateVertices B Q S).card:ℝ) := by
      apply sum_le_sum
      intro Q hQ
      have hQF := hF Q (hF1sub hQ)
      have hcap := core_actual_twice_charge_private_caps B h Q hQF.1 S hs hQF.2 hSpos _ (hcharge Q (hF1sub hQ))
      have hnn : 0<(corePrivateVertices B Q S).card := by
        by_contra! hn
        exact (mem_sdiff.mp hQ).2 (mem_filter.mpr ⟨hF1sub hQ,by omega⟩)
      exact hcap.2 hnn
    rw [←mul_sum] at hh
    have hpR : (∑ Q∈F1,((corePrivateVertices B Q S).card:ℝ))≤(P.card:ℝ) := by exact_mod_cast hpc
    linarith only [hh,hpR]
  have hOin (Q : Finset (Fin b)) (hQ : Q∈F0) :
      coreOutsideVertices B Q S ∈ W.powersetCard 2 := by
    have hQF := hF Q (hF0sub hQ)
    refine mem_powersetCard.mpr ⟨?_,core_outside_vertices_card B Q hQF.1 S hs hQF.2⟩
    intro z hz
    have hhigh := core_outside_vertices_high B Q hQF.1 S hQF.2 hz
    have hn : ¬privateCoreVertex B S z := by
      intro hp
      have hzP : z∈corePrivateVertices B Q S := mem_filter.mpr ⟨hz,hp⟩
      have hcard := card_pos.mpr ⟨z,hzP⟩
      have he := (mem_filter.mp hQ).2
      omega
    exact mem_filter.mpr ⟨hhigh,hn⟩
  have hOinj : ∀ Q∈F0,∀ R∈F0,coreOutsideVertices B Q S=coreOutsideVertices B R S→Q=R := by
    intro Q hQ R hR he
    exact core_outside_vertices_injective B Q R (hF Q (hF0sub hQ)).1 (hF R (hF0sub hR)).1
      S (hF Q (hF0sub hQ)).2 (hF R (hF0sub hR)).2 he
  have himage : F0.image (fun Q=>coreOutsideVertices B Q S)⊆W.powersetCard 2 := by
    intro O hO
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hO
    exact hOin Q hQ
  have hWsub : W⊆highSignaturePoints B S 9 := filter_subset _ _
  have hW : W.card≤8 := le_trans (card_le_card hWsub) hN
  have scalar : ∀ n : Fin 9,Nat.choose n.val 2≤8*n.val := by decide
  have hcount := card_le_card himage
  rw [card_image_of_injOn hOinj,card_powersetCard] at hcount
  have hF0c := le_trans hcount (scalar ⟨W.card,by omega⟩)
  have h0charge : (∑ Q∈F0,charge Q)≤65*(W.card:ℝ) := by
    have hh : (∑ Q∈F0,charge Q)≤∑ _Q∈F0,(26/5:ℝ) := by
      apply sum_le_sum
      intro Q hQ
      have hQF := hF Q (hF0sub hQ)
      exact (core_actual_twice_charge_private_caps B h Q hQF.1 S hs hQF.2 hSpos _ (hcharge Q (hF0sub hQ))).1
        (mem_filter.mp hQ).2
    simp [nsmul_eq_mul] at hh
    have hF0R : (F0.card:ℝ)≤8*(W.card:ℝ) := by exact_mod_cast hF0c
    have hw0 : 0≤(W.card:ℝ) := by positivity
    linarith
  have hpart : (∑ Q∈F1,charge Q)+(∑ Q∈F0,charge Q)=∑ Q∈F,charge Q := sum_sdiff hF0sub
  have htotal := core_private_shared_partition B S
  change P.card+W.card=(highSignaturePoints B S 9).card at htotal
  have hc : (P.card:ℝ)+(W.card:ℝ)=((highSignaturePoints B S 9).card:ℝ) := by exact_mod_cast htotal
  linarith only [hpart,hpcharge,h0charge,hc]

theorem core_twice_charge_bound_small_excess (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (hSpos : 13<(through B S).card)
    (hS18 : (through B S).card≤18)
    (F : Finset (Finset (Fin b)))
    (hF : ∀ Q∈F,IsActualCore B Q ∧ S⊆commonCorePoints B Q)
    (charge : Finset (Fin b)→ℝ)
    (hcharge : ∀ Q∈F,charge Q≤26*(6-((corePositivePairs B Q).card:ℝ))/((corePositivePairs B Q).card:ℝ)) :
    (∑ Q∈F,charge Q)≤130 := by
  classical
  have hFc : F.card≤1 := by
    by_contra! hh
    obtain ⟨Q,hQ,R,hR,hne⟩ := one_lt_card.mp hh
    exact hne (actual_two_cores_excess_le_five B h Q R (hF Q hQ).1 (hF R hR).1
      S (hF Q hQ).2 (hF R hR).2 hS18)
  have hbound (Q : Finset (Fin b)) (hQ : Q∈F) : charge Q≤130 := by
    have hQF := hF Q hQ
    have hp : (corePrivateVertices B Q S).card≤2 := by
      have hh := card_le_card (filter_subset (privateCoreVertex B S) (coreOutsideVertices B Q S))
      rwa [core_outside_vertices_card B Q hQF.1 S hs hQF.2] at hh
    have hh := core_actual_twice_charge_private_caps B h Q hQF.1 S hs hQF.2 hSpos _ (hcharge Q hQ)
    by_cases hn : (corePrivateVertices B Q S).card=0
    · have h := hh.1 hn
      linarith
    · have h1 := hh.2 (by omega)
      have hpR : ((corePrivateVertices B Q S).card:ℝ)≤2 := by exact_mod_cast hp
      linarith
  have hh : (∑ Q∈F,charge Q)≤∑ _Q∈F,(130:ℝ) := sum_le_sum hbound
  simp [nsmul_eq_mul] at hh
  have hFR : (F.card:ℝ)≤1 := by exact_mod_cast hFc
  linarith
#print axioms core_twice_charge_bound_all
#print axioms core_twice_charge_bound_small_excess
end DotLean001
