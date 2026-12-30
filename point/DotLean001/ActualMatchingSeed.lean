import DotLean001.ActualLinkLabels
import DotLean001.ActualProfileCounts
import DotLean001.EqualDegreeMatching
import DotLean001.ExceptionalMatching
open Finset
open scoped BigOperators
namespace DotLean001

def actualSmallOccurrences (B : Family b) (S : Finset Point) : Finset Point :=
  (univ\S).filter (fun z => (linkSignature B S z).card=4)

def actualFullOccurrences (B : Family b) (S : Finset Point) : Finset Point :=
  (univ\S).filter (fun z => (linkSignature B S z).card=13)

def smallSignatureFamily (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) : Finset (Finset PLabel) :=
  (actualSmallOccurrences B S).image (labeledSignature B S e)

def actualSmallDegree (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (v : PLabel) : Nat :=
  ((actualSmallOccurrences B S).filter (fun z => v∈labeledSignature B S e z)).card

def actualDegreeCap (B : Family b) (S : Finset Point) : Nat :=
  38-(actualFullOccurrences B S).card

def actualCappedLabels (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) : Finset PLabel :=
  univ.filter (fun v => actualSmallDegree B S e v=actualDegreeCap B S)

theorem actual_small_signatures_size (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (A : Finset PLabel)
    (hA : A∈smallSignatureFamily B S e) : A.card=4 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hA
  rw [labeledSignature_card]
  exact (mem_filter.mp hz).2

theorem actual_small_signatures_meet (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (e : (↥(through B S)) ≃ PLabel) (A C : Finset PLabel)
    (hA : A∈smallSignatureFamily B S e) (hC : C∈smallSignatureFamily B S e) :
    (A∩C).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
  exact labeledSignature_meet B h S hs ht e x y
    (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_sdiff.mp (mem_filter.mp hy).1).2

theorem labeled_full_signature (B : Family b) (S : Finset Point)
    (e : (↥(through B S)) ≃ PLabel) (z : Point) (hfull : z∈actualFullOccurrences B S) :
    labeledSignature B S e z=univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [labeledSignature_card,(mem_filter.mp hfull).2]
  simp [PLabel]

-- These are genuine disjoint occurrences from the 38 signatures through
-- the chosen label, so their sum is bounded by 38.
theorem actual_small_full_union_bound (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2)
    (e : (↥(through B S)) ≃ PLabel) (v : PLabel) :
    actualSmallDegree B S e v + (actualFullOccurrences B S).card ≤ 38 := by
  classical
  let M := (actualSmallOccurrences B S).filter (fun z => v∈labeledSignature B S e z)
  let F := actualFullOccurrences B S
  let T := (univ\S).filter (fun z => v∈labeledSignature B S e z)
  have hsub : M∪F ⊆ T := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hz).1,by rw [labeled_full_signature B S e z hz]; simp⟩
  have hd : Disjoint M F := by
    rw [disjoint_left]
    intro z hzM hzF
    have hm : (linkSignature B S z).card=4 := (mem_filter.mp (mem_filter.mp hzM).1).2
    have hf : (linkSignature B S z).card=13 := (mem_filter.mp hzF).2
    omega
  have hb := card_le_card hsub
  have hc : T.card=38 := labeledSignature_degree B h S hs e v
  rw [card_union_of_disjoint hd,hc] at hb
  exact hb

theorem actual_small_degree_cap (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2)
    (e : (↥(through B S)) ≃ PLabel) (v : PLabel) :
    actualSmallDegree B S e v ≤ actualDegreeCap B S := by
  have hb := actual_small_full_union_bound B h S hs e v
  unfold actualDegreeCap
  omega

-- A capped label has exhausted the 38 actual signatures among small and
-- full occurrences, hence cannot lie in any intermediate-sized signature.
theorem capped_avoids_intermediate (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2)
    (e : (↥(through B S)) ≃ PLabel) (z : Point) (hz : z∈univ\S)
    (hlo : 4<(linkSignature B S z).card) (hhi : (linkSignature B S z).card<13)
    (v : PLabel) (hv : v∈actualCappedLabels B S e) :
    v∉labeledSignature B S e z := by
  classical
  let M := (actualSmallOccurrences B S).filter (fun y => v∈labeledSignature B S e y)
  let F := actualFullOccurrences B S
  let T := (univ\S).filter (fun y => v∈labeledSignature B S e y)
  have hMF : M∪F ⊆ T := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hy).1,by rw [labeled_full_signature B S e y hy]; simp⟩
  have hd : Disjoint M F := by
    rw [disjoint_left]
    intro y hyM hyF
    have hm : (linkSignature B S y).card=4 := (mem_filter.mp (mem_filter.mp hyM).1).2
    have hf : (linkSignature B S y).card=13 := (mem_filter.mp hyF).2
    omega
  have hc : T.card=38 := labeledSignature_degree B h S hs e v
  have hfe : F.card≤38 := by
    have hh := actual_small_full_union_bound B h S hs e v
    change M.card+F.card≤38 at hh
    omega
  have hcap : M.card=38-F.card := (mem_filter.mp hv).2
  have hcard : (M∪F).card=38 := by
    rw [card_union_of_disjoint hd,hcap]
    omega
  have hnot : z∉M∪F := by
    intro hm
    rcases mem_union.mp hm with hm | hf
    · have hsmall : (linkSignature B S z).card=4 := (mem_filter.mp (mem_filter.mp hm).1).2
      omega
    · have hfull : (linkSignature B S z).card=13 := (mem_filter.mp hf).2
      omega
  intro hmem
  have hins : insert z (M∪F) ⊆ T := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_filter.mpr ⟨hz,hmem⟩
    · exact hMF hy
  have hb := card_le_card hins
  rw [card_insert_of_not_mem hnot,hcard,hc] at hb
  omega

theorem actual_capped_bound (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2)
    (e : (↥(through B S)) ≃ PLabel) (z : Point) (hz : z∈univ\S)
    (hlo : 4<(linkSignature B S z).card) (hhi : (linkSignature B S z).card<13) :
    (actualCappedLabels B S e).card≤13-(linkSignature B S z).card := by
  have hsub : actualCappedLabels B S e⊆univ\labeledSignature B S e z := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,capped_avoids_intermediate B h S hs e z hz hlo hhi v hv⟩
  have hc := card_le_card hsub
  rw [card_sdiff (subset_univ _),labeledSignature_card] at hc
  simpa [PLabel] using hc

-- Extending weights by zero lets the exceptional case delete one occurrence,
-- even when that occurrence was the only copy of a distinct signature.
theorem fractional_matching_extend (E F : Finset (Finset PLabel)) (hsub : F⊆E)
    (hF : ∃ w : Finset PLabel→ℝ, (∀ A∈F,0≤w A) ∧
      (∀ v,load F w v≤1) ∧ 3<∑ A∈F,w A) :
    ∃ w : Finset PLabel→ℝ, (∀ A∈E,0≤w A) ∧
      (∀ v,load E w v≤1) ∧ 3<∑ A∈E,w A := by
  classical
  obtain ⟨w,hn,hl,hW⟩ := hF
  let w' := fun A => if A∈F then w A else 0
  have hf : E.filter (fun A => A∈F)=F := by
    ext A
    simp only [mem_filter]
    exact ⟨And.right,fun ha => ⟨hsub ha,ha⟩⟩
  refine ⟨w',?_,?_,?_⟩
  · intro A _
    by_cases ha : A∈F
    · simp [w',ha,hn A ha]
    · simp [w',ha]
  · intro v
    have he : load E w' v=load F w v := by
      unfold load w'
      have hh (A : Finset PLabel) :
          (if v∈A then (if A∈F then w A else 0) else 0)=
          (if A∈F then (if v∈A then w A else 0) else 0) := by
        by_cases hv : v∈A <;> by_cases ha : A∈F <;> simp [hv,ha]
      simp_rw [hh]
      rw [←sum_filter,hf]
    rw [he]
    exact hl v
  · dsimp [w']
    rw [←sum_filter,hf]
    exact hW

-- Main seed lemma. No assumption of projective-plane structure.
theorem actual_matching_seed (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (hd : 0≤orderedLinkDeviation B S)
    (e : (↥(through B S)) ≃ PLabel) :
    ∃ w : Finset PLabel→ℝ, (∀ A∈smallSignatureFamily B S e,0≤w A) ∧
      (∀ v,load (smallSignatureFamily B S e) w v≤1) ∧
      3<∑ A∈smallSignatureFamily B S e,w A := by
  classical
  let p := actualTightProfile B S
  let M := actualSmallOccurrences B S
  let sig := labeledSignature B S e
  let d := actualDegreeCap B S
  have hp : p∈exactProfiles := actual_profile_one_of_27 B h S hs ht hd
  obtain ⟨hpos,hcase⟩ := exact_profile_matching_cases p hp
  have hn : M.card=118-p.length := actual_small_population_count B h S hs ht
  have hu : (actualFullOccurrences B S).card=p.count 9 := (actual_profile_full_count B S).symm
  have he : d=38-p.count 9 := by dsimp [d,actualDegreeCap]; rw [hu]
  have hdpos : 0<d := by omega
  have hcap : ∀ v : PLabel,(M.filter (fun z => v∈sig z)).card≤d :=
    actual_small_degree_cap B h S hs e
  change ∃ w : Finset PLabel→ℝ, (∀ A∈M.image sig,0≤w A) ∧
      (∀ v,load (M.image sig) w v≤1) ∧ 3<∑ A∈M.image sig,w A
  rcases hcase with hsurplus | hequal | hnegative
  · exact fractional_matching_from_occurrences M sig d hdpos hcap (by omega)
  · obtain ⟨hcount,h7or8⟩ := hequal
    obtain ⟨k,hk,hkp⟩ : ∃ k : Nat, (k=7 ∨ k=8) ∧ k∈p := by
      rcases h7or8 with h7 | h8
      · exact ⟨7,Or.inl rfl,h7⟩
      · exact ⟨8,Or.inr rfl,h8⟩
    have hkpos : 0<k := by rcases hk with rfl | rfl <;> decide
    obtain ⟨z,hz,hzsize⟩ := actual_profile_part_witness B S k hkpos hkp
    have hb := actual_capped_bound B h S hs e z hz
      (by omega) (by rcases hk with rfl | rfl <;> omega)
    have hC : (actualCappedLabels B S e).card≤2 := by
      rcases hk with rfl | rfl <;> omega
    exact fractional_matching_equal_count M sig d hdpos hcap (by omega) hC
  · obtain ⟨hzero,hlen,h8⟩ := hnegative
    have hd38 : d=38 := by omega
    have hM : M.card=113 := by omega
    obtain ⟨z,hz,hzs⟩ := actual_profile_part_witness B S 8 (by decide) h8
    have hb := actual_capped_bound B h S hs e z hz (by omega) (by omega)
    have hC : (actualCappedLabels B S e).card≤1 := by omega
    obtain ⟨M',hsub,hM',hcap'⟩ := reduced_occurrence_degree M sig d hdpos hcap hC
    have hsur : 3*(d-1)<M'.card := by omega
    have hp' : 0<d-1 := by omega
    have hm := fractional_matching_from_occurrences M' sig (d-1) hp' hcap' hsur
    exact fractional_matching_extend (M.image sig) (M'.image sig) (image_subset_image hsub) hm

#print axioms actual_small_signatures_size
#print axioms actual_small_signatures_meet
#print axioms capped_avoids_intermediate
#print axioms actual_matching_seed
end DotLean001
