import DotLean001.ActualLineCoreChargeBound
open Finset
open scoped BigOperators
namespace DotLean001

theorem actual_core_neighbor_charge_excluded (B : Family b) (h : IsCovering B)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q)
    (a b' y : Point) (hab : a≠b') (hay : a≠y) (hby : b'≠y)
    (hS : ({a,b'}:Finset Point)⊆commonCorePoints B Q)
    (hS15 : (through B ({a,b'}:Finset Point)).card≤15)
    (ht : (through B ({a,y}:Finset Point)).card=13)
    (h11 : 11≤(linkSignature B ({a,y}:Finset Point) b').card)
    (h12 : (linkSignature B ({a,y}:Finset Point) b').card≤12) : False := by
  let S : Finset Point := {a,b'}
  let T : Finset Point := {a,y}
  let C := commonCorePoints B Q
  have hQcard := (actual_core_card B Q hQ).1
  have ha : a∈C := hS (by simp)
  have hb : b'∈C := hS (by simp)
  by_cases hy : y∈C
  · have hT : T⊆C := by
      intro z hz
      simp only [T,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    have he := actual_core_tight_pair_recovers B Q hQ T hT ht
    have hh : Q⊆linkSignature B T b' := by
      intro i hi
      have hTi : i∈through B T := he.symm ▸ hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [insert_subset_iff]
      exact ⟨(mem_filter.mp hb).2 i hi,(mem_filter.mp hTi).2⟩
    have hcard := card_le_card hh
    rw [hQcard] at hcard
    change (linkSignature B T b').card≤12 at h12
    omega
  · have he : linkSignature B T b'=linkSignature B S y := by
      unfold linkSignature
      congr 1
      ext z
      simp [T,S,or_assoc,or_left_comm,or_comm]
    let U := linkSignature B S y
    have hQsub := core_common_pair_through_subset B Q S hS
    have hUsub : U⊆through B S := signature_subset B S y
    have hsub := union_subset hQsub hUsub
    have hu := card_le_card hsub
    have hInt : (Q∩U).card≤7 := by
      have hh : Q∩U⊆Q.filter (fun i=>y∈B i) := by
        intro i hi
        obtain ⟨hiQ,hiU⟩ := mem_inter.mp hi
        have hsi : insert y S⊆B i := (mem_filter.mp hiU).2
        exact mem_filter.mpr ⟨hiQ,hsi (mem_insert_self _ _)⟩
      exact le_trans (card_le_card hh) (actual_core_outside_degree B h Q hQ y hy)
    have hh := card_union_add_card_inter Q U
    change (through B S).card≤15 at hS15
    change 11≤(linkSignature B T b').card at h11
    rw [he] at h11
    change 11≤U.card at h11
    omega
#print axioms actual_core_neighbor_charge_excluded
end DotLean001
