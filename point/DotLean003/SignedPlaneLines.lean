import DotLean003.SignedLineDeviation
open Finset
open scoped BigOperators
namespace DotLean003.Signed
open DotLean002

section PairPartition
variable {P I : Type*} [Fintype P] [DecidableEq P] [DecidableEq I]

theorem plane_ordered_pair_partition {q : ℕ} (plane : Plane q P)
    (w : P×P→ℤ) :
    (∑ ij∈orderedPairs (univ : Finset P),w ij)=
      ∑ L∈plane.lines,∑ ij∈orderedPairs L,w ij := by
  have he : orderedPairs (univ : Finset P)=plane.lines.biUnion orderedPairs := by
    ext ij
    rcases ij with ⟨i,j⟩
    constructor
    · intro hj
      have hne := ((ordered_pair_mem univ i j).mp hj).2.2
      obtain ⟨L,hL,_⟩ := plane.join i j hne
      exact mem_biUnion.mpr ⟨L,hL.1,(ordered_pair_mem L i j).mpr ⟨hL.2.1,hL.2.2,hne⟩⟩
    · intro hj
      obtain ⟨L,_,hjL⟩ := mem_biUnion.mp hj
      exact (ordered_pair_mem univ i j).mpr ⟨mem_univ _,mem_univ _,
        ((ordered_pair_mem L i j).mp hjL).2.2⟩
  rw [he,sum_biUnion]
  intro A hA C hC hneAC
  simp only [Function.onFun,disjoint_left]
  intro ij hiA hiC
  rcases ij with ⟨i,j⟩
  obtain ⟨hi,hj,hne⟩ := (ordered_pair_mem A i j).mp hiA
  obtain ⟨hic,hjc,_⟩ := (ordered_pair_mem C i j).mp hiC
  obtain ⟨L,_,hu⟩ := plane.join i j hne
  exact hneAC ((hu A ⟨hA,hi,hj⟩).trans (hu C ⟨hC,hic,hjc⟩).symm)

def pairEmbedding (e : P ↪ I) : (P×P) ↪ (I×I) :=
  ⟨fun ij=>(e ij.1,e ij.2),fun a b h=>Prod.ext
    (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))⟩

theorem orderedPairs_map (e : P ↪ I) (S : Finset P) :
    orderedPairs (S.map e)=(orderedPairs S).map (pairEmbedding e) := by
  ext ij
  rcases ij with ⟨i,j⟩
  constructor
  · intro h
    obtain ⟨hi,hj,hne⟩ := (ordered_pair_mem (S.map e) i j).mp h
    obtain ⟨a,ha,he⟩ := mem_map.mp hi
    obtain ⟨b,hb,hf⟩ := mem_map.mp hj
    have hab : a≠b := by intro hab; subst b; exact hne (he.symm.trans hf)
    exact mem_map.mpr ⟨(a,b),(ordered_pair_mem S a b).mpr ⟨ha,hb,hab⟩,
      Prod.ext he hf⟩
  · intro h
    obtain ⟨p,hp,he⟩ := mem_map.mp h
    rcases p with ⟨a,b⟩
    obtain ⟨ha,hb,hab⟩ := (ordered_pair_mem S a b).mp hp
    have hi : e a=i := congrArg Prod.fst he
    have hj : e b=j := congrArg Prod.snd he
    refine (ordered_pair_mem (S.map e) i j).mpr ⟨mem_map.mpr ⟨a,ha,hi⟩,
      mem_map.mpr ⟨b,hb,hj⟩,?_⟩
    intro h
    exact hab (e.injective (hi.trans (h.trans hj.symm)))

end PairPartition

variable {q : ℕ}

def labelEmbedding (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) :
    (↥(through B S)) ↪ Spectral.Pt q := ⟨Subtype.val,Subtype.val_injective⟩

def lineLabels (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (L : Finset (↥(through B S))) : Finset (Spectral.Pt q) :=
  L.map (labelEmbedding B S)

theorem lineLabels_univ (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) :
    lineLabels B S univ=through B S := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,he⟩ := mem_map.mp hi
    have h : j.val=i := he
    rw [←h]
    exact j.property
  · intro hi
    exact mem_map.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩

theorem recovered_line_covers (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (L : Finset (↥(through B S))) (hL : L.Nonempty)
    (hmeet : ∀ z∈univ\S,(labelSignature B S z∩L).Nonempty) :
    ∀ z : Spectral.Pt q, ∃ i∈lineLabels B S L,z∈B i := by
  intro z
  by_cases hz : z∈S
  · obtain ⟨j,hj⟩ := hL
    have hjS : S⊆B j.val := (mem_filter.mp j.property).2
    exact ⟨j.val,mem_map.mpr ⟨j,hj,rfl⟩,hjS hz⟩
  · obtain ⟨j,hj⟩ := hmeet z (mem_sdiff.mpr ⟨mem_univ _,hz⟩)
    obtain ⟨hjs,hjL⟩ := mem_inter.mp hj
    have hzb : z∈B j.val := by simpa [labelSignature] using hjs
    exact ⟨j.val,mem_map.mpr ⟨j,hjL,rfl⟩,hzb⟩

theorem link_lineOrdered_eq (B : Spectral.Family q) (S : Finset (Spectral.Pt q)) :
    orderedLinkDeviation B S=lineOrderedDeviation B (through B S) := by
  unfold orderedLinkDeviation lineOrderedDeviation
  apply sum_congr rfl
  intro ij hij
  rcases ij with ⟨i,j⟩
  have hne := ((ordered_pair_mem (through B S) i j).mp hij).2.2
  simp [devZ,hne]

theorem line_deviation_mapped (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (L : Finset (↥(through B S))) :
    lineOrderedDeviation B (lineLabels B S L)=
      ∑ ij∈orderedPairs L,devZ B (ij.1.val,ij.2.val) := by
  unfold lineLabels lineOrderedDeviation
  rw [orderedPairs_map,sum_map] <;> rfl

theorem plane_deviation_partition (B : Spectral.Family q) (S : Finset (Spectral.Pt q))
    (plane : Plane q (↥(through B S))) : orderedLinkDeviation B S =
      ∑ L∈plane.lines,lineOrderedDeviation B (lineLabels B S L) := by
  calc
    orderedLinkDeviation B S = lineOrderedDeviation B (through B S) := link_lineOrdered_eq B S
    _ = lineOrderedDeviation B (lineLabels B S univ) := congrArg (lineOrderedDeviation B) (lineLabels_univ B S).symm
    _ = _ := by
      rw [line_deviation_mapped]
      rw [plane_ordered_pair_partition plane]
      simp_rw [line_deviation_mapped]

/-- Each recovered line covers the actual universe, and every distinct pair
of labels belongs to exactly one line. This closes Lemma 3.3's bound d_p≤r. -/
theorem actual_link_plane_bound (hq : 4≤q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (S : Finset (Spectral.Pt q))
    (plane : Plane q (↥(through B S)))
    (hmeet : ∀ z∈univ\S,∀ L∈plane.lines,(labelSignature B S z∩L).Nonempty) :
    orderedLinkDeviation B S≤2*(r q:ℤ) := by
  rw [plane_deviation_partition B S plane]
  calc
    _ ≤ ∑ L∈plane.lines,(2:ℤ) := by
      apply sum_le_sum
      intro L hL
      have hLc : L.card=q+1 := plane.size L hL
      have hLne : L.Nonempty := card_pos.mp (by omega)
      have hcard : (lineLabels B S L).card=q+1 := by simp [lineLabels,hLc]
      have hcov := recovered_line_covers B S L hLne (fun z hz=>hmeet z hz L hL)
      exact (actual_line_ordered_bound hq B h _ hcard hcov).1
    _ = _ := by
      rw [sum_const,plane.line_card]
      simp [DotLean002.planeSize,r,pow_two,nsmul_eq_mul,mul_comm]

#print axioms actual_link_plane_bound
end DotLean003.Signed
