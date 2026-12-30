import DotLean001.ActualLineProfile
import DotLean001.ActualProfileCounts
open Finset
open scoped BigOperators
namespace DotLean001

def commonCorePoints (B : Family b) (Q : Finset (Fin b)) : Finset Point :=
  univ.filter (fun z=>∀ i∈Q,z∈B i)

def IsActualCore (B : Family b) (Q : Finset (Fin b)) : Prop :=
  ∃ S : Finset Point, S.card=2 ∧ Q=through B S ∧ Q.card=13 ∧ actualTightProfile B S∈coreProfiles

theorem core_profile_part_limit (p : List Nat) (hp : p∈coreProfiles) :
    p.count 9=2 ∧ ∀ g∈p,g=9 ∨ g≤3 := by
  have hh : ∀ p∈coreProfiles,p.count 9=2 ∧ ∀ g∈p,g=9 ∨ g≤3 := by decide
  exact hh p hp

theorem core_points_as_full (B : Family b) (S : Finset Point) (ht : (through B S).card=13) :
    commonCorePoints B (through B S) =
      S∪((univ\S).filter (fun z=>(linkSignature B S z).card=13)) := by
  ext z
  simp only [commonCorePoints,mem_filter,mem_univ,true_and,mem_union,mem_sdiff]
  constructor
  · intro hz
    by_cases hzs : z∈S
    · exact Or.inl hzs
    · right
      refine ⟨hzs,?_⟩
      have he : linkSignature B S z=through B S := by
        apply Subset.antisymm (signature_subset B S z)
        intro i hi
        simp only [linkSignature,through,mem_filter,mem_univ,true_and,insert_subset_iff]
        exact ⟨hz i hi,(mem_filter.mp hi).2⟩
      exact he.symm ▸ ht
  · rintro (hz|⟨hzs,hcard⟩)
    · intro i hi
      exact (mem_filter.mp hi).2 hz
    · have he : linkSignature B S z=through B S := by
        apply eq_of_subset_of_card_le (signature_subset B S z)
        rw [ht,hcard]
      intro i hi
      have hh : i∈linkSignature B S z := he.symm ▸ hi
      have hh' : insert z S⊆B i := (mem_filter.mp hh).2
      exact hh' (mem_insert_self _ _)

theorem actual_core_card (B : Family b) (Q : Finset (Fin b)) (hQ : IsActualCore B Q) :
    Q.card=13 ∧ (commonCorePoints B Q).card=4 := by
  obtain ⟨S,hs,rfl,ht,hp⟩ := hQ
  refine ⟨ht,?_⟩
  rw [core_points_as_full B S ht]
  have hh := (core_profile_part_limit _ hp).1
  rw [actual_profile_full_count] at hh
  have hdis : Disjoint S ((univ\S).filter (fun z=>(linkSignature B S z).card=13)) := by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.mp (mem_filter.mp hx').1).2 hx
  rw [card_union_of_disjoint hdis,hs,hh]

theorem actual_core_outside_degree (B : Family b) (h : IsCovering B)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q) (z : Point) (hz : z∉commonCorePoints B Q) :
    linePointDegree B Q z≤7 := by
  obtain ⟨S,hs,rfl,ht,hp⟩ := hQ
  have hzs : z∉S := by
    intro he
    apply hz
    rw [core_points_as_full B S ht]
    exact mem_union.mpr (Or.inl he)
  have hz13 : (linkSignature B S z).card≠13 := by
    intro he
    apply hz
    rw [core_points_as_full B S ht]
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzs⟩,he⟩))
  rw [line_degree_as_signature_intersection B S _ (Subset.rfl) z]
  rw [inter_eq_right.mpr (signature_subset B S z)]
  by_cases h4 : (linkSignature B S z).card=4
  · omega
  · have hb := signature_card_bounds B h S hs ht z hzs
    have hmem : z∈positiveSignaturePoints B S := by
      unfold positiveSignaturePoints signatureExcess
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzs⟩,by omega⟩
    have hpart : signatureExcess B S z∈actualTightProfile B S :=
      (actual_profile_excess_mem B S _).mpr ⟨z,hmem,rfl⟩
    have hh := (core_profile_part_limit _ hp).2 _ hpart
    unfold signatureExcess at hh
    omega

theorem actual_core_tight_pair_recovers (B : Family b) (Q : Finset (Fin b))
    (hQ : IsActualCore B Q) (S : Finset Point) (hsub : S⊆commonCorePoints B Q)
    (ht : (through B S).card=13) : through B S=Q := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro z hz
    exact (mem_filter.mp (hsub hz)).2 i hi
  · rw [ht,(actual_core_card B Q hQ).1]

theorem actual_core_ne_common (B : Family b) (Q R : Finset (Fin b))
    (hQ : IsActualCore B Q) (hR : IsActualCore B R) (hne : Q≠R) :
    commonCorePoints B Q≠commonCorePoints B R := by
  intro he
  obtain ⟨S,hs,hS,hQc,hp⟩ := hR
  have hsub : S⊆commonCorePoints B R := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro i hi
    rw [hS] at hi
    exact (mem_filter.mp hi).2 hz
  have hh : through B S=Q := actual_core_tight_pair_recovers B Q hQ S (by rwa [he]) (hS ▸ hQc)
  exact hne (hh.symm.trans hS.symm)

theorem actual_distinct_cores_meet_le_seven (B : Family b) (h : IsCovering B)
    (Q R : Finset (Fin b)) (hQ : IsActualCore B Q) (hR : IsActualCore B R) (hne : Q≠R) :
    (Q∩R).card≤7 := by
  have hcommon := actual_core_ne_common B Q R hQ hR hne
  have hsub : ¬commonCorePoints B Q⊆commonCorePoints B R := by
    intro he
    apply hcommon
    apply eq_of_subset_of_card_le he
    rw [(actual_core_card B R hR).2,(actual_core_card B Q hQ).2]
  obtain ⟨z,hzQ,hzR⟩ : ∃ z∈commonCorePoints B Q,z∉commonCorePoints B R := by
    by_contra! hn
    exact hsub hn
  have hh : Q∩R⊆R.filter (fun i=>z∈B i) := by
    intro i hi
    obtain ⟨hiQ,hiR⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hiR,(mem_filter.mp hzQ).2 i hiQ⟩
  have hc := card_le_card hh
  exact le_trans hc (actual_core_outside_degree B h R hR z hzR)

theorem core_common_pair_through_subset (B : Family b) (Q : Finset (Fin b))
    (S : Finset Point) (hS : S⊆commonCorePoints B Q) : Q⊆through B S := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun z hz=>(mem_filter.mp (hS hz)).2 i hi⟩

theorem actual_two_cores_excess_le_five (B : Family b) (h : IsCovering B)
    (Q R : Finset (Fin b)) (hQ : IsActualCore B Q) (hR : IsActualCore B R)
    (S : Finset Point) (hSQ : S⊆commonCorePoints B Q) (hSR : S⊆commonCorePoints B R)
    (ht : (through B S).card≤18) : Q=R := by
  by_contra hne
  have hcap := actual_distinct_cores_meet_le_seven B h Q R hQ hR hne
  have hsub := union_subset (core_common_pair_through_subset B Q S hSQ) (core_common_pair_through_subset B R S hSR)
  have hh := card_le_card hsub
  have hi := card_union_add_card_inter Q R
  rw [(actual_core_card B Q hQ).1,(actual_core_card B R hR).1] at hi
  omega
#print axioms actual_core_card
#print axioms actual_core_outside_degree
#print axioms actual_distinct_cores_meet_le_seven
#print axioms actual_two_cores_excess_le_five
end DotLean001
