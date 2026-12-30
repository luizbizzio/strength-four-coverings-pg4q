import DotLean001.ActualLineCore
open Finset
open scoped BigOperators
namespace DotLean001

theorem actual_core_positive_pair (B : Family 120) (h : IsCovering B)
    (Q : Finset (Fin 120)) (hQ : IsActualCore B Q) :
    ∃ P : Finset Point, P.card=2 ∧ P⊆commonCorePoints B Q ∧ 13<(through B P).card := by
  let C := commonCorePoints B Q
  have hC : C.card=4 := (actual_core_card B Q hQ).2
  have hQc : Q.card=13 := (actual_core_card B Q hQ).1
  let U := (univ : Finset (Fin 120))\Q
  have hUc : U.card=107 := by
    unfold U
    rw [card_sdiff (subset_univ Q),hQc]
    norm_num
  have hcount (x : Point) (hx : x∈C) :
      (U.filter (fun i=>x∈B i)).card=27 := by
    have hsub : Q⊆through B {x} := core_common_pair_through_subset B Q {x} (by simpa using hx)
    have hcard := regular_if_le_120 B h (by omega) x
    have he : U.filter (fun i=>x∈B i)=(through B {x})\Q := by
      ext i
      simp [U,through,and_comm]
    rw [he,card_sdiff hsub,hcard,hQc]
  have hsum : (∑ i∈U,(B i∩C).card)=108 := by
    have he (i : Fin 120) : (B i∩C).card=∑ x∈C,if x∈B i then (1:Nat) else 0 := by
      rw [←sum_filter]
      have hh : C.filter (fun x=>x∈B i)=B i∩C := by ext x; simp [and_comm]
      rw [hh]
      simp
    simp_rw [he]
    rw [sum_comm]
    have hh (x : Point) (hx : x∈C) : (∑ i∈U,if x∈B i then (1:Nat) else 0)=27 := by
      rw [←sum_filter]
      simpa using hcount x hx
    rw [sum_congr rfl hh]
    simp [hC]
  have hh : ∃ i∈U,1<(B i∩C).card := by
    by_contra! hn
    have hl : (∑ i∈U,(B i∩C).card)≤∑ _i∈U,(1:Nat) := sum_le_sum hn
    simp [hsum,hUc] at hl
  obtain ⟨i,hi,hi2⟩ := hh
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hi2
  let P : Finset Point := {x,y}
  have hP : P.card=2 := by simp [P,hxy]
  have hsub : P⊆C := by
    intro z hz
    simp only [P,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (mem_inter.mp hx).2
    · exact (mem_inter.mp hy).2
  have hPB : P⊆B i := by
    intro z hz
    simp only [P,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (mem_inter.mp hx).1
    · exact (mem_inter.mp hy).1
  have hni : i∉Q := (mem_sdiff.mp hi).2
  have hinc : insert i Q⊆through B P := by
    intro j hj
    simp only [mem_insert] at hj
    rcases hj with rfl|hj
    · exact mem_filter.mpr ⟨mem_univ _,hPB⟩
    · exact core_common_pair_through_subset B Q P hsub hj
  have hcc := card_le_card hinc
  rw [card_insert_of_not_mem hni,hQc] at hcc
  exact ⟨P,hP,hsub,by omega⟩

theorem actual_core_common_degree (B : Family b) (Q : Finset (Fin b))
    (hQ : IsActualCore B Q) (x : Point) (hx : x∈commonCorePoints B Q) :
    linePointDegree B Q x=13 := by
  unfold linePointDegree
  have he : Q.filter (fun i=>x∈B i)=Q := by
    ext i
    simp only [mem_filter]
    exact ⟨And.left,fun hi=>⟨hi,(mem_filter.mp hx).2 i hi⟩⟩
  rw [he,(actual_core_card B Q hQ).1]
#print axioms actual_core_positive_pair
end DotLean001
