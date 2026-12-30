import DotLean003.FinalPointTransfers

namespace DotLean003.FinalAllocation
noncomputable section
open Finset DotLean002
open scoped BigOperators
set_option maxHeartbeats 3000000
variable {q : ℕ}

/-- Unit-excess noncore recipient: choose the actual minimum-omission
incoming source, confine all its distinct third-point witnesses, bound
their total charge, and apply the corrected retained-label compression. -/
theorem actual_unit_transfer_capacity (hq : 4 ≤ q) (B : Spectral.Family q)
    (hB : Spectral.Regular q B) (cover : Covers (v q) (k q) 4 (v q) B)
    (R : Plan B) (u : Finset (Spectral.Pt q)) (hu1 : (through B u).card=r q+1)
    (hne : (transferSources B R u).Nonempty) :
    localDeviation B u+transferPortion B R u < pointCap q := by
  let T := transferSources B R u
  let f (p : ↥T) := (transferInfo B R u p).s.h
  have hattach : T.attach.Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨⟨p,hp⟩,by simp⟩
  obtain ⟨p0,hp0,hmin⟩ := finite_minimum T.attach f hattach
  let p := p0.val.val
  let t := transferInfo B R u p0
  let s := t.s
  let S := p∪s.T
  let I := through B p
  let P := through B u
  let U := I∩P
  let D := I\U
  let W := incomingWitnesses B R u
  obtain ⟨hpc,ht,hd⟩ := sources_data B p p0.val.property
  have hdis : Disjoint p s.T := by
    apply disjoint_left.mpr
    intro z hzp hzT
    exact (mem_sdiff.mp (s.outside hzT)).2 hzp
  have hS : S.card=q+1 := by
    dsimp [S]
    rw [card_union_of_disjoint hdis,hpc,s.count]
    omega
  have hRecipient : u={t.a,s.w} := t.recipientEq
  have hScontains : ({t.a,s.w}:Finset (Spectral.Pt q)) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · apply mem_union.mpr
      left
      exact (congrArg (fun P => t.a ∈ P) t.sourceEq).mpr (by simp)
    · exact mem_union.mpr (Or.inr s.selected)
  have hneq : t.a ≠ s.w := info_recipient_distinct B p u t
  have hUeq : through B (insert s.w p)=U := by
    change _=through B p∩through B u
    exact (through_pair_link_inter B p t.a t.y s.w t.sourceEq).trans
      (congrArg (fun Z=>through B p∩through B Z) hRecipient.symm)
  have hUcount : U.card+s.h=r q := by
    have hh := s.omission
    rw [hUeq] at hh
    have hle := card_le_card (show U ⊆ I from inter_subset_left)
    change U.card ≤ (through B p).card at hle
    rw [ht] at hle
    omega
  have hDcount : D.card=s.h := by
    dsimp [D]
    rw [card_sdiff inter_subset_left]
    change (through B p).card-U.card=s.h
    rw [ht]
    omega
  have hIremove : I\D=U := by
    ext i
    simp only [D,U,mem_sdiff,mem_inter]
    tauto
  have hParams := selected_params hq B p s
  have hh3 : s.h ≤ 3 := hParams.1.trans hParams.2.1
  have hOutside : ∀ z ∉ S,(I.filter (fun i=>z ∈ B i)).card ≤ 2*(q+1)+3 := by
    intro z hz
    exact (Compression.outside_selected_degree_bound B p s.T s.X s.tail z hz).trans
      (by omega)
  have hW : ∀ z ∈ W,z ≠ t.a ∧ z ≠ s.w ∧
      (through B ({t.a,s.w,z}:Finset (Spectral.Pt q))).card+3 ≥ r q := by
    intro z hz
    obtain ⟨hn,hcount⟩ := witness_data hq B R u z hz
    rw [hRecipient] at hn
    have hza : z ≠ t.a := fun he=>hn (by simp [he])
    have hzw : z ≠ s.w := fun he=>hn (by simp [he])
    have hEq : ({t.a,s.w,z}:Finset (Spectral.Pt q))=insert z u := by
      calc
        ({t.a,s.w,z}:Finset (Spectral.Pt q)) = insert z {t.a,s.w} := by
          ext y
          simp only [mem_insert,mem_singleton]
          tauto
        _ = insert z u := congrArg (insert z) hRecipient.symm
    exact ⟨hza,hzw,by rwa [hEq]⟩
  obtain ⟨_,hWcount⟩ := Compression.unit_witness_confinement hq B t.a s.w hneq S hS
    hScontains I U inter_subset_left P (congrArg (through B) hRecipient) hu1 inter_subset_right
    s.h hUcount hh3 hOutside W hW
  have hTcount : T.card ≤ q-1 := by rwa [show W.card=T.card from witness_count_exact B R u] at hWcount
  have hTR : (T.card:ℝ) ≤ (q:ℝ)-1 := by
    have hn : T.card+1 ≤ q := by omega
    have hr : (T.card:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast hn
    linarith only [hr]
  have hEach (z : ↥(sources B)) (hz : z ∈ T) :
      localDeviation B z.val/2 ≤ Compression.sourceCap q s.h/2 := by
    let t' := transferInfo B R u ⟨z,hz⟩
    have hdev := source_dev_cap hq B z.val t'.s
    have hm : s.h ≤ t'.s.h := hmin ⟨z,hz⟩ (by simp)
    obtain ⟨h4,h5,h6⟩ := info_h_caps hq B z.val u t'
    have hc := Compression.sourceCap_monotone_valid hq s.positive hm h4 h5 h6
    exact div_le_div_of_nonneg_right (hdev.trans hc) (by norm_num)
  have hCharge : transferPortion B R u ≤ ((q:ℝ)-1)*Compression.sourceCap q s.h/2 := by
    change ∑ z ∈ T,(localDeviation B z.val/2) ≤ _
    calc
      _ ≤ ∑ _z ∈ T,(Compression.sourceCap q s.h/2) := sum_le_sum hEach
      _ = (T.card:ℝ)*(Compression.sourceCap q s.h/2) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hTR
          (div_nonneg (Compression.sourceCap_nonnegative q s.h) (by norm_num : 0 ≤ (2:ℝ)))
        nlinarith only [hh]
  have hsub : (through B p)\D ⊆ P := by
    change I\D ⊆ P
    rw [hIremove]
    exact inter_subset_right
  have hFinal := Compression.noncore_unit_capacity hq B hB cover p s.T D P s.w
    hpc ht s.outside s.count (show D ⊆ through B p from fun i hi=>(mem_sdiff.mp hi).1)
    s.h s.X s.positive hDcount s.selected s.omission s.sum s.minimum s.cap4 s.cap5 s.cap6
    s.single3 s.polynom hu1 hsub (transferPortion B R u) hCharge
  exact hFinal

end
end DotLean003.FinalAllocation
