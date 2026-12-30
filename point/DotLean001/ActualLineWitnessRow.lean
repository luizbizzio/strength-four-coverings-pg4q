import DotLean001.ActualLineCoreOneCharge
open Finset
open scoped BigOperators
namespace DotLean001

theorem tight_full_signature_row_lower (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (w : Point) (hws : w∉S) (hw13 : (linkSignature B S w).card=13)
    (i : Fin b) (hi : i∈through B S) :
    -9≤∑ j∈(through B S).erase i,orderedBlockDev B (i,j) := by
  let Q := through B S
  let R := Q.erase i
  let I := insert w S
  have hR : R.card=12 := by unfold R; rw [card_erase_of_mem hi,ht]
  have hI : I.card=3 := by unfold I; rw [card_insert_of_not_mem hws,hs]
  have hfull : linkSignature B S w=Q := by
    apply eq_of_subset_of_card_le (signature_subset B S w)
    rw [hw13,ht]
  have hIall (j : Fin b) (hj : j∈Q) : I⊆B j := by
    have hjs : j∈linkSignature B S w := by rwa [hfull]
    exact (mem_filter.mp hjs).2
  have hIi : I⊆B i := hIall i hi
  have hdegreeI (z : Point) (hz : z∈I) : linePointDegree B R z=12 := by
    unfold linePointDegree
    have he : R.filter (fun j=>z∈B j)=R := by
      ext j
      simp only [mem_filter]
      exact ⟨And.left,fun hj=>⟨hj,hIall j (mem_erase.mp hj).2 hz⟩⟩
    rw [he,hR]
  have hdegreeOut (z : Point) (hz : z∈B i\I) : 3≤ linePointDegree B R z := by
    have hzS : z∉S := fun hm=>(mem_sdiff.mp hz).2 (mem_insert_of_mem hm)
    have hmin := actual_triple_degree_through_ge4 B h S hs z hzS
    have he : Q.filter (fun j=>z∈B j)=insert i (R.filter (fun j=>z∈B j)) := by
      ext j
      simp only [mem_filter,mem_insert,R,mem_erase]
      constructor
      · rintro ⟨hQ,hz'⟩
        by_cases heji : j=i
        · exact Or.inl heji
        · exact Or.inr ⟨⟨heji,hQ⟩,hz'⟩
      · rintro (rfl|⟨⟨_,hj⟩,hz'⟩)
        · exact ⟨hi,(mem_sdiff.mp hz).1⟩
        · exact ⟨hj,hz'⟩
    have hnot : i∉R.filter (fun j=>z∈B j) := by simp [R]
    have hecard := congrArg Finset.card he
    rw [card_insert_of_not_mem hnot] at hecard
    change linePointDegree B Q z = linePointDegree B R z+1 at hecard
    change 4≤ linePointDegree B Q z at hmin
    omega
  have hsum : 147≤∑ z∈B i,linePointDegree B R z := by
    have hsplit := sum_sdiff (f:=linePointDegree B R) hIi
    have hinside : (∑ z∈I,linePointDegree B R z)=36 := by
      rw [sum_congr rfl hdegreeI]
      simp [hI]
    have hout : ((B i)\I).card=37 := by rw [card_sdiff hIi,h.1 i,hI]
    have hge : (∑ _z∈B i\I,(3:Nat))≤∑ z∈B i\I,linePointDegree B R z := sum_le_sum hdegreeOut
    rw [hinside] at hsplit
    simp [hout] at hge
    omega
  have hcount : (∑ j∈R,(B i∩B j).card)=∑ z∈B i,linePointDegree B R z := by
    have he (j : Fin b) : (B i∩B j).card=∑ z∈B i,if z∈B j then (1:Nat) else 0 := by
      rw [←sum_filter]
      have hf : (B i).filter (fun z=>z∈B j)=B i∩B j := by ext z; simp
      rw [hf]
      simp
    simp_rw [he,linePointDegree_indicator]
    rw [sum_comm]
  rw [←hcount] at hsum
  have hsumZ : (147:ℤ)≤∑ j∈R,((B i∩B j).card:ℤ) := by exact_mod_cast hsum
  have hterm (j : Fin b) (hj : j∈R) : orderedBlockDev B (i,j)=((B i∩B j).card:ℤ)-13 := by
    have hij := Ne.symm (mem_erase.mp hj).1
    simp [orderedBlockDev,hij]
  change -9≤∑ j∈R,orderedBlockDev B (i,j)
  rw [sum_congr rfl hterm,sum_sub_distrib]
  simp [hR,nsmul_eq_mul]
  omega

theorem actual_type_A_subdeviation (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (w : Point) (hws : w∉S) (hw13 : (linkSignature B S w).card=13)
    (hd : orderedLinkDeviation B S≤16)
    (U : Finset (Fin b)) (hU : U⊆through B S) (hcU : U.card=12) :
    lineOrderedDeviation B U≤34 := by
  let Q := through B S
  have hc : (Q\U).card=1 := by rw [card_sdiff hU,ht,hcU]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(Q\U).card by omega)
  obtain ⟨hiQ,hiU⟩ := mem_sdiff.mp hi
  have he : Q=insert i U := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro j hj
      simp only [mem_insert] at hj
      rcases hj with rfl|hj
      · exact hiQ
      · exact hU hj
    · rw [ht,card_insert_of_not_mem hiU,hcU]
  have hr := tight_full_signature_row_lower B h S hs ht w hws hw13 i hiQ
  change -9≤∑ j∈Q.erase i,orderedBlockDev B (i,j) at hr
  rw [he,erase_insert hiU] at hr
  have hde : lineOrderedDeviation B Q=orderedLinkDeviation B S := by
    unfold lineOrderedDeviation orderedLinkDeviation
    apply sum_congr rfl
    intro q hq
    rcases q with ⟨i,j⟩
    simp [orderedBlockDev,((ordered_pair_mem Q i j).mp hq).2.2]
  rw [he,line_deviation_insert B U i hiU] at hde
  omega

theorem actual_type_B_subdeviation (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (w : Point) (hws : w∉S) (hw13 : (linkSignature B S w).card=13)
    (hd : orderedLinkDeviation B S≤10)
    (hmax : ∀ q∈orderedPairs (through B S),orderedBlockDev B q≤1)
    (U : Finset (Fin b)) (hU : U⊆through B S) (hcU : U.card=11) :
    lineOrderedDeviation B U≤48 := by
  let Q := through B S
  have hc : (Q\U).card=2 := by rw [card_sdiff hU,ht,hcU]
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1<(Q\U).card by omega)
  obtain ⟨hiQ,hiU⟩ := mem_sdiff.mp hi
  obtain ⟨hjQ,hjU⟩ := mem_sdiff.mp hj
  have hin : i∉insert j U := by simp [hij,hiU]
  have he : Q=insert i (insert j U) := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro k hk
      simp only [mem_insert] at hk
      rcases hk with rfl|rfl|hk
      · exact hiQ
      · exact hjQ
      · exact hU hk
    · rw [ht,card_insert_of_not_mem hin,card_insert_of_not_mem hjU,hcU]
  have hrowi := tight_full_signature_row_lower B h S hs ht w hws hw13 i hiQ
  have hrowj := tight_full_signature_row_lower B h S hs ht w hws hw13 j hjQ
  change -9≤∑ k∈Q.erase i,orderedBlockDev B (i,k) at hrowi
  change -9≤∑ k∈Q.erase j,orderedBlockDev B (j,k) at hrowj
  have herj : Q.erase j=insert i U := by
    rw [he]
    ext k
    simp only [mem_erase,mem_insert]
    constructor
    · rintro ⟨hkj,hki|hkj'|hkU⟩
      · exact Or.inl hki
      · exact False.elim (hkj hkj')
      · exact Or.inr hkU
    · rintro (rfl|hkU)
      · exact ⟨hij,Or.inl rfl⟩
      · exact ⟨fun he=>hjU (he ▸ hkU),Or.inr (Or.inr hkU)⟩
  rw [he,erase_insert hin,sum_insert hjU] at hrowi
  rw [herj,sum_insert hiU,ordered_dev_symm B j i] at hrowj
  have hdev := hmax (i,j) ((ordered_pair_mem Q i j).mpr ⟨hiQ,hjQ,hij⟩)
  have hde : lineOrderedDeviation B Q=orderedLinkDeviation B S := by
    unfold lineOrderedDeviation orderedLinkDeviation
    apply sum_congr rfl
    intro q hq
    rcases q with ⟨i,j⟩
    simp [orderedBlockDev,((ordered_pair_mem Q i j).mp hq).2.2]
  rw [he,line_deviation_insert B (insert j U) i hin,line_deviation_insert B U j hjU,sum_insert hjU] at hde
  omega
#print axioms tight_full_signature_row_lower
#print axioms actual_type_A_subdeviation
#print axioms actual_type_B_subdeviation
end DotLean001
