import DotLean001.ActualLineFinalCounts
import DotLean001.ActualLinePositiveMoments
open Finset
open scoped BigOperators
namespace DotLean001

def privateCoreVertex (B : Family b) (S : Finset Point) (z : Point) : Prop :=
    ∃ a : Point,a∈S ∧ (through B ({a,z}:Finset Point)).card=13

noncomputable def coreOutsideVertices (B : Family b) (Q : Finset (Fin b)) (S : Finset Point) : Finset Point :=
    commonCorePoints B Q\S

noncomputable def corePrivateVertices (B : Family b) (Q : Finset (Fin b)) (S : Finset Point) : Finset Point := by
    classical
    exact (coreOutsideVertices B Q S).filter (privateCoreVertex B S)

noncomputable def highPrivateVertices (B : Family b) (S : Finset Point) : Finset Point := by
    classical
    exact (highSignaturePoints B S 9).filter (privateCoreVertex B S)

noncomputable def highSharedVertices (B : Family b) (S : Finset Point) : Finset Point := by
    classical
    exact (highSignaturePoints B S 9).filter (fun z=>¬privateCoreVertex B S z)

def corePositivePairs (B : Family b) (Q : Finset (Fin b)) : Finset (Finset Point) :=
    ((commonCorePoints B Q).powersetCard 2).filter (fun P=>13<(through B P).card)

theorem core_outside_vertices_card (B : Family b) (Q : Finset (Fin b)) (hQ : IsActualCore B Q)
    (S : Finset Point) (hs : S.card=2) (hS : S⊆commonCorePoints B Q) :
    (coreOutsideVertices B Q S).card=2 := by
  unfold coreOutsideVertices
  rw [card_sdiff hS,(actual_core_card B Q hQ).2,hs]

theorem core_outside_vertices_high (B : Family b) (Q : Finset (Fin b)) (hQ : IsActualCore B Q)
    (S : Finset Point) (hS : S⊆commonCorePoints B Q) :
    coreOutsideVertices B Q S⊆highSignaturePoints B S 9 := by
  intro z hz
  obtain ⟨hzC,hzS⟩ := mem_sdiff.mp hz
  have hsub : Q⊆linkSignature B S z := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [insert_subset_iff]
    exact ⟨(mem_filter.mp hzC).2 i hi,(mem_filter.mp (core_common_pair_through_subset B Q S hS hi)).2⟩
  have hcard := card_le_card hsub
  rw [(actual_core_card B Q hQ).1] at hcard
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzS⟩,by unfold signatureExcess; omega⟩

theorem core_private_is_unique (B : Family b) (Q R : Finset (Fin b))
    (hQ : IsActualCore B Q) (hR : IsActualCore B R)
    (S : Finset Point) (hSQ : S⊆commonCorePoints B Q) (hSR : S⊆commonCorePoints B R)
    (z : Point) (hzQ : z∈corePrivateVertices B Q S) (hzR : z∈corePrivateVertices B R S) :
    Q=R := by
  classical
  obtain ⟨hzQ,hp⟩ := mem_filter.mp hzQ
  obtain ⟨a,ha,hat⟩ := hp
  have hzC1 := (mem_sdiff.mp hzQ).1
  have hzC2 := (mem_sdiff.mp (mem_filter.mp hzR).1).1
  have hQsub : ({a,z}:Finset Point)⊆commonCorePoints B Q := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hSQ ha
    · exact hzC1
  have hRsub : ({a,z}:Finset Point)⊆commonCorePoints B R := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hSR ha
    · exact hzC2
  exact (actual_core_tight_pair_recovers B Q hQ _ hQsub hat).symm.trans
    (actual_core_tight_pair_recovers B R hR _ hRsub hat)

theorem core_outside_vertices_injective (B : Family b) (Q R : Finset (Fin b))
    (hQ : IsActualCore B Q) (hR : IsActualCore B R)
    (S : Finset Point) (hSQ : S⊆commonCorePoints B Q) (hSR : S⊆commonCorePoints B R)
    (he : coreOutsideVertices B Q S=coreOutsideVertices B R S) : Q=R := by
  by_contra hne
  have hh := actual_core_ne_common B Q R hQ hR hne
  apply hh
  have hp : S∪coreOutsideVertices B Q S=commonCorePoints B Q := by
    ext x
    simp only [coreOutsideVertices,mem_union,mem_sdiff]
    constructor
    · rintro (hx|⟨hx,_⟩)
      · exact hSQ hx
      · exact hx
    · intro hx
      by_cases he : x∈S
      · exact Or.inl he
      · exact Or.inr ⟨hx,he⟩
  have hr : S∪coreOutsideVertices B R S=commonCorePoints B R := by
    ext x
    simp only [coreOutsideVertices,mem_union,mem_sdiff]
    constructor
    · rintro (hx|⟨hx,_⟩)
      · exact hSR hx
      · exact hx
    · intro hx
      by_cases he : x∈S
      · exact Or.inl he
      · exact Or.inr ⟨hx,he⟩
  exact hp.symm.trans ((congrArg (S∪·) he).trans hr)

theorem core_positive_card_at_most_six (B : Family b) (Q : Finset (Fin b))
    (hQ : IsActualCore B Q) : (corePositivePairs B Q).card≤6 := by
  have hcard := card_le_card (filter_subset (fun P=>13<(through B P).card) ((commonCorePoints B Q).powersetCard 2))
  rw [card_powersetCard,(actual_core_card B Q hQ).2] at hcard
  exact hcard

theorem card_filter_partition_exact {α : Type*} [DecidableEq α]
    (T : Finset α) (p : α→Prop) [DecidablePred p] :
    (T.filter p).card + (T.filter (fun x=>¬p x)).card = T.card := by
  have hu : T.filter p ∪ T.filter (fun x=>¬p x)=T := by
    ext x
    simp only [mem_union,mem_filter]
    tauto
  have hi : T.filter p ∩ T.filter (fun x=>¬p x)=∅ := by
    ext x
    simp only [mem_inter,mem_filter,not_mem_empty]
    tauto
  have hc := card_union_add_card_inter (T.filter p) (T.filter (fun x=>¬p x))
  rw [hu,hi,card_empty,add_zero] at hc
  exact hc.symm

theorem core_private_shared_partition (B : Family b) (S : Finset Point) :
    (highPrivateVertices B S).card+(highSharedVertices B S).card=(highSignaturePoints B S 9).card := by
  classical
  unfold highPrivateVertices highSharedVertices
  exact card_filter_partition_exact _ _
#print axioms core_outside_vertices_high
#print axioms core_private_is_unique
end DotLean001
