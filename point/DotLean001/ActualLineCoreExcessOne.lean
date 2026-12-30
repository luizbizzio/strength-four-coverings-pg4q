import DotLean001.ActualLineCoreExclusion
import DotLean001.ActualLineCross
open Finset
open scoped BigOperators
namespace DotLean001

theorem core_line_deviation_le26 (B : Family b) (h : IsCovering B)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q) : lineOrderedDeviation B Q≤26 := by
  obtain ⟨S,hs,rfl,ht,hp⟩ := hQ
  have hbound : ∀ p∈coreProfiles,(Int.ofNat ((p.map (fun g : Nat => (g*g : Nat))).sum))≤172 := by decide
  have hm := actual_profile_moment_exact B h S hs ht
  have he : lineOrderedDeviation B (through B S)=orderedLinkDeviation B S := by
    unfold lineOrderedDeviation orderedLinkDeviation
    apply sum_congr rfl
    intro q hq
    rcases q with ⟨i,j⟩
    simp [orderedBlockDev,((ordered_pair_mem (through B S) i j).mp hq).2.2]
  rw [he,hm]
  have hh := hbound _ hp
  omega

theorem core_outside_extra_budget (B : Family b) (h : IsCovering B)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q) :
    (∑ z∈univ\(commonCorePoints B Q), (linePointDegree B Q z-4))=4 := by
  obtain ⟨S,hs,rfl,ht,hp⟩ := hQ
  let C := commonCorePoints B (through B S)
  have hC := (actual_core_card B _ ⟨S,hs,rfl,ht,hp⟩).2
  change C.card=4 at hC
  have hsub : S⊆C := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,fun i hi=>(mem_filter.mp hi).2 hz⟩
  have hparts : (univ\S)\(C\S)=univ\C := by
    ext z
    simp only [mem_sdiff]
    constructor
    · rintro ⟨⟨hu,hsn⟩,hn⟩
      exact ⟨hu,fun hc=>hn ⟨hc,hsn⟩⟩
    · rintro ⟨hu,hcn⟩
      exact ⟨⟨hu,fun hs=>hcn (hsub hs)⟩,fun hh=>hcn hh.1⟩
  have hcsub : C\S⊆univ\S := by intro z hz; exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩
  let g := fun z : Point=>linePointDegree B (through B S) z-4
  have hsum : (∑ z∈univ\S,g z)=22 := by
    have he (z : Point) : g z=(linkSignature B S z).card-4 := by
      unfold g
      rw [line_degree_as_signature_intersection B S _ (Subset.rfl),
         inter_eq_right.mpr (signature_subset B S z)]
    simp_rw [he]
    exact tight_link_excess B h S hs ht
  have hin (z : Point) (hz : z∈C\S) : g z=9 := by
    have hh : linePointDegree B (through B S) z=13 :=
      actual_core_common_degree B _ ⟨S,hs,rfl,ht,hp⟩ z (mem_sdiff.mp hz).1
    unfold g
    rw [hh]
  have hCS : (C\S).card=2 := by rw [card_sdiff hsub,hC,hs]
  have hsplit := sum_sdiff (f:=g) hcsub
  rw [hparts,hsum,sum_congr rfl hin] at hsplit
  simp [hCS] at hsplit
  change (∑ z∈univ\C,g z)=4
  omega

theorem core_outside_degree_ge4 (B : Family b) (h : IsCovering B)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q) (z : Point) (hz : z∉commonCorePoints B Q) :
    4≤linePointDegree B Q z := by
  obtain ⟨S,hs,rfl,ht,hp⟩ := hQ
  have hzs : z∉S := by
    intro hzS
    exact hz (mem_filter.mpr ⟨mem_univ _,fun i hi=>(mem_filter.mp hi).2 hzS⟩)
  rw [line_degree_as_signature_intersection B S _ (Subset.rfl) z,
       inter_eq_right.mpr (signature_subset B S z)]
  exact triple_min B h _ (by rw [card_insert_of_not_mem hzs,hs])

theorem core_external_intersection_sum (B : Family b) (h : IsCovering B)
    (Q : Finset (Fin b)) (hQ : IsActualCore B Q) (i : Fin b) :
    let m := (B i∩commonCorePoints B Q).card
    (∑ j∈Q,(B i∩B j).card)≤164+9*m := by
  let C := commonCorePoints B Q
  let m := (B i∩C).card
  have he (j : Fin b) : (B i∩B j).card=∑ z∈B i,if z∈B j then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hf : (B i).filter (fun z=>z∈B j)=B i∩B j := by ext z; simp
    rw [hf]
    simp
  have hcount : (∑ j∈Q,(B i∩B j).card)=∑ z∈B i,linePointDegree B Q z := by
    simp_rw [he,linePointDegree_indicator]
    rw [sum_comm]
  let I := B i∩C
  have hI : I⊆B i := inter_subset_left
  have hpart := sum_sdiff (f:=linePointDegree B Q) hI
  have hset : (B i)\I=(B i)\C := by
    ext z
    simp only [I,mem_sdiff,mem_inter]
    tauto
  rw [hset] at hpart
  have hin (z : Point) (hz : z∈I) : linePointDegree B Q z=13 :=
    actual_core_common_degree B Q hQ z (mem_inter.mp hz).2
  have hsI : (∑ z∈I,linePointDegree B Q z)=13*m := by
    rw [sum_congr rfl hin]
    simp [I,m,Nat.mul_comm]
  have hD : ((B i)\C).card=40-m := by
    rw [←hset,card_sdiff hI,h.1 i] <;> rfl
  have hout : (∑ z∈B i\C,linePointDegree B Q z)≤4*(40-m)+4 := by
    have hsub : B i\C⊆univ\C := by intro z hz; exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩
    have hbudget := core_outside_extra_budget B h Q hQ
    change (∑ z∈univ\C,(linePointDegree B Q z-4))=4 at hbudget
    have hcap : (∑ z∈B i\C,(linePointDegree B Q z-4))≤4 := by
      calc
        (∑ z∈B i\C,(linePointDegree B Q z-4)) ≤
            ∑ z∈univ\C,(linePointDegree B Q z-4) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ = 4 := hbudget
    have hh (z : Point) (hz : z∈B i\C) : linePointDegree B Q z=(linePointDegree B Q z-4)+4 := by
      have hh := core_outside_degree_ge4 B h Q hQ z (mem_sdiff.mp hz).2
      omega
    rw [sum_congr rfl hh,sum_add_distrib]
    simp [hD,Nat.mul_comm]
    omega
  have hm : m≤40 := by
    have hh := card_le_card hI
    rw [h.1 i] at hh
    exact hh
  rw [←hcount,hsI] at hpart
  change (∑ j∈Q,(B i∩B j).card)≤164+9*m
  omega
#print axioms core_outside_extra_budget
#print axioms core_external_intersection_sum
end DotLean001
