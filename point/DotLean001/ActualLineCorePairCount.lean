import DotLean001.ActualLineCoreVertices
open Finset
open scoped BigOperators
namespace DotLean001

theorem core_positive_card_lower (B : Family b) (h : IsCovering B)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q)
    (S : Finset Point) (hs : S.card=2) (hS : S⊆commonCorePoints B Q)
    (hSpos : 13<(through B S).card) :
    5-2*(corePrivateVertices B Q S).card≤(corePositivePairs B Q).card := by
  classical
  let C := commonCorePoints B Q
  let O := coreOutsideVertices B Q S
  let V := O.filter (fun z=>¬privateCoreVertex B S z)
  have hO : O.card=2 := core_outside_vertices_card B Q hQ S hs hS
  have hsplit : (corePrivateVertices B Q S).card+V.card=2 := by
    have h := card_filter_partition_exact O (privateCoreVertex B S)
    simpa [corePrivateVertices,V,O,hO] using h
  let F := S.product V
  let f : Point×Point→Finset Point := fun q=>{q.1,q.2}
  have hFx (x : Point×Point) (hx : x∈F) : x.1∈S ∧ x.2∉S := by
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    exact ⟨h1,(mem_sdiff.mp (mem_filter.mp h2).1).2⟩
  have hinj : ∀ x∈F,∀ y∈F,f x=f y→x=y := by
    rintro ⟨a,z⟩ hx ⟨b,w⟩ hy he
    obtain ⟨ha,hz⟩ := hFx (a,z) hx
    obtain ⟨hb,hw⟩ := hFx (b,w) hy
    have ha' : a∈f (a,z) := by simp [f]
    rw [he] at ha'
    have heab : a=b := by
      have hh : a=b ∨ a=w := by simpa [f] using ha'
      rcases hh with hh|hh
      · exact hh
      · exact False.elim (hw (hh ▸ ha))
    subst b
    have hz' : z∈f (a,z) := by simp [f]
    rw [he] at hz'
    have hezw : z=w := by
      have hh : z=a ∨ z=w := by simpa [f] using hz'
      rcases hh with hh|hh
      · exact False.elim (hz (hh.symm ▸ ha))
      · exact hh
    subst w
    rfl
  have hsub : F.image f⊆corePositivePairs B Q := by
    intro P hP
    obtain ⟨⟨a,z⟩,hq,rfl⟩ := mem_image.mp hP
    obtain ⟨ha,hzV⟩ := mem_product.mp hq
    obtain ⟨hzO,hn⟩ := mem_filter.mp hzV
    obtain ⟨hzC,hzS⟩ := mem_sdiff.mp hzO
    have haz : a≠z := fun he=>hzS (he ▸ ha)
    have hcard : (f (a,z)).card=2 := by simp [f,haz]
    have hfsub : f (a,z)⊆C := by
      intro x hx
      simp only [f,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hS ha
      · exact hzC
    have hmin := pair_min B h _ hcard
    have hpos : 13<(through B (f (a,z))).card := by
      by_contra! hle
      have ht : (through B ({a,z}:Finset Point)).card=13 := by
        change (through B ({a,z}:Finset Point)).card≤13 at hle
        change 13≤(through B ({a,z}:Finset Point)).card at hmin
        omega
      exact hn ⟨a,ha,ht⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hfsub,hcard⟩,hpos⟩
  have hSn : S∉F.image f := by
    intro he
    obtain ⟨⟨a,z⟩,hq,hqeq⟩ := mem_image.mp he
    obtain ⟨ha,hz⟩ := hFx (a,z) hq
    have hm : z∈f (a,z) := by simp [f]
    exact hz (hqeq ▸ hm)
  have hSpos' : S∈corePositivePairs B Q := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS,hs⟩,hSpos⟩
  have hsub' : insert S (F.image f)⊆corePositivePairs B Q := by
    intro P hp
    simp only [mem_insert] at hp
    rcases hp with rfl|hp
    · exact hSpos'
    · exact hsub hp
  have hc := card_le_card hsub'
  rw [card_insert_of_not_mem hSn,card_image_of_injOn hinj] at hc
  have hFc : F.card=S.card*V.card := by unfold F; exact card_product S V
  rw [hFc,hs] at hc
  omega

theorem core_twice_charge_private_caps (p n : Nat) (hp : p≤2) (hn : n≤6) (hn0 : 1≤n)
    (hpn : 5-2*p≤n) (j : ℝ)
    (hj : j≤26*(6-(n:ℝ))/(n:ℝ)) :
    (p=0 → j≤26/5) ∧ (p>0 → j≤65*(p:ℝ)) := by
  interval_cases p <;> interval_cases n <;> norm_num at * <;> linarith

theorem core_actual_twice_charge_private_caps (B : Family b) (h : IsCovering B)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q)
    (S : Finset Point) (hs : S.card=2) (hS : S⊆commonCorePoints B Q)
    (hSpos : 13<(through B S).card) (j : ℝ)
    (hj : j≤26*(6-((corePositivePairs B Q).card:ℝ))/((corePositivePairs B Q).card:ℝ)) :
    ((corePrivateVertices B Q S).card=0 → j≤26/5) ∧
    (0<(corePrivateVertices B Q S).card → j≤65*((corePrivateVertices B Q S).card:ℝ)) := by
  classical
  have hp : (corePrivateVertices B Q S).card≤2 := by
    have hh := card_le_card (filter_subset (privateCoreVertex B S) (coreOutsideVertices B Q S))
    rwa [core_outside_vertices_card B Q hQ S hs hS] at hh
  have hn0 : 1≤(corePositivePairs B Q).card :=
    card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS,hs⟩,hSpos⟩⟩
  exact core_twice_charge_private_caps _ _ hp (core_positive_card_at_most_six B Q hQ) hn0
    (core_positive_card_lower B h Q hQ S hs hS hSpos) j hj
#print axioms core_positive_card_lower
#print axioms core_actual_twice_charge_private_caps
end DotLean001
