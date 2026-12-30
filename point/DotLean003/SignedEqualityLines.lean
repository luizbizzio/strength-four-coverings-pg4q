import DotLean003.SignedCoreFacts
import DotLean003.LineConcentration

open Finset
open scoped BigOperators
namespace DotLean003.Signed
open DotLean002
variable {q : ℕ}

theorem line_deviation_nonnegative (B : Spectral.Family q) (U : Finset (Spectral.Pt q))
    (hD : ∀ i j,0≤Spectral.Delta B i j) : 0≤lineOrderedDeviation B U := by
  unfold lineOrderedDeviation
  apply sum_nonneg
  intro ij _
  rcases ij with ⟨i,j⟩
  have hh := hD i j
  rw [←devZ_real] at hh
  exact_mod_cast hh

theorem actual_line_deficit_zero (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (U : Finset (Spectral.Pt q))
    (hU : U.card=q+1)
    (hcover : ∀ z : Spectral.Pt q,∃ i∈U,z∈B i)
    (hD : ∀ i j,0≤Spectral.Delta B i j) :
    (lineFullPoints B U).card=r q := by
  classical
  let C := lineFullPoints B U
  let Z := (univ : Finset (Spectral.Pt q))\C
  let m := fun z=>(linePointDegree B U z:ℤ)
  let eta := (r q:ℤ)-(C.card:ℤ)
  obtain ⟨heta,hsum,hd⟩ := line_deficit_identities hq B h U hU hcover
  change 0≤eta at heta
  change (∑ z∈Z,(m z-1))=1+(q:ℤ)*eta at hsum
  change lineOrderedDeviation B U=-eta*(q:ℤ)*((q:ℤ)+1)+(∑ z∈Z,m z*(m z-1)) at hd
  have hnon := line_deviation_nonnegative B U hD
  have hb := (actual_line_ordered_bound hq B h U hU hcover).2.2
  change 0<eta → lineOrderedDeviation B U ≤ (q:ℤ)*(1-eta) at hb
  have hqZ : (4:ℤ)≤q := by exact_mod_cast hq
  have hEtaLt : eta≤1 := by
    apply le_of_not_gt
    intro hn
    have hh := hb (by omega)
    have hmul := mul_le_mul_of_nonneg_left (show 1-eta≤-1 by omega) (by omega : 0≤(q:ℤ))
    nlinarith only [hh,hmul,hnon,hqZ]
  have hEtaZero : eta=0 := by
    by_contra hn
    have he : eta=1 := by omega
    rw [he,mul_one] at hsum
    rw [he] at hd
    let e := fun z=>(linePointDegree B U z:ℝ)-1
    have hbnd (z : Spectral.Pt q) (hz : z∈Z) : 0≤e z ∧ e z≤(q:ℝ)-1 := by
      obtain ⟨ha,hb⟩ := line_noncommon_degree_bounds B U hU hcover z hz
      have ha' : 1≤(linePointDegree B U z:ℝ) := by exact_mod_cast ha
      have hb' : (linePointDegree B U z:ℝ)≤(q:ℝ) := by exact_mod_cast hb
      dsimp [e]
      exact ⟨by linarith,by linarith⟩
    have hsumR : (∑ z∈Z,e z)=(q:ℝ)+1 := by
      have hh := congrArg (fun n:ℤ=>(n:ℝ)) hsum
      dsimp only at hh
      push_cast at hh
      dsimp [m] at hh
      push_cast at hh
      dsimp [e]
      linarith only [hh]
    have hdR : (lineOrderedDeviation B U:ℝ) =
        -(q:ℝ)*((q:ℝ)+1)+∑ z∈Z,(e z+1)*e z := by
      have hh := congrArg (fun n:ℤ=>(n:ℝ)) hd
      dsimp only at hh
      push_cast at hh
      dsimp [m] at hh
      push_cast at hh
      have hterm (z : Spectral.Pt q) (hz : z∈Z) :
          (e z+1)*e z=(linePointDegree B U z:ℝ)*((linePointDegree B U z:ℝ)-1) := by
        dsimp [e]
        ring
      rw [sum_congr rfl hterm]
      linarith only [hh]
    have hdEq : (lineOrderedDeviation B U:ℝ)/2 =
        -(q:ℝ)*((q:ℝ)+1)/2+∑ z∈Z,e z*(e z+1)/2 := by
      have hsumEq : (∑ z∈Z,e z*(e z+1)/2) =
          (∑ z∈Z,(e z+1)*e z)/2 := by
        rw [sum_div]
        apply sum_congr rfl
        intro z hz
        ring
      rw [hsumEq,hdR]
      ring
    have hnR : (0:ℝ)≤(lineOrderedDeviation B U:ℝ)/2 :=
      div_nonneg (by exact_mod_cast hnon) (by norm_num)
    exact line_eta_one_impossible Z e (by exact_mod_cast hq)
      (fun z hz=>(hbnd z hz).1) (fun z hz=>(hbnd z hz).2) hsumR hdEq hnR
  dsimp [eta,C] at hEtaZero
  exact_mod_cast (show ((lineFullPoints B U).card:ℤ)=(r q:ℤ) by omega)

theorem actual_line_eq_degrees (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (U : Finset (Spectral.Pt q))
    (hU : U.card=q+1)
    (hcover : ∀ z : Spectral.Pt q,∃ i∈U,z∈B i)
    (hD : ∀ i j,0≤Spectral.Delta B i j) :
    lineOrderedDeviation B U=2 ∧
    ∀ z : Spectral.Pt q, linePointDegree B U z=q+1 ∨ linePointDegree B U z≤2 := by
  have hC := actual_line_deficit_zero hq B h U hU hcover hD
  have he : (r q:ℤ)-((lineFullPoints B U).card:ℤ)=0 := by rw [hC]; ring
  have hDev := (actual_line_ordered_bound hq B h U hU hcover).2.1 he
  obtain ⟨_,hsum,_⟩ := line_deficit_identities hq B h U hU hcover
  change (∑ z∈univ\lineFullPoints B U,((linePointDegree B U z:ℤ)-1))=
      1+(q:ℤ)*((r q:ℤ)-((lineFullPoints B U).card:ℤ)) at hsum
  rw [he,mul_zero,add_zero] at hsum
  refine ⟨hDev,?_⟩
  intro z
  by_cases hz : z∈lineFullPoints B U
  · exact Or.inl (by simpa [lineFullPoints,hU] using hz)
  · have hzZ := mem_sdiff.mpr ⟨mem_univ z,hz⟩
    have hn (i : Spectral.Pt q) (hi : i∈univ\lineFullPoints B U) :
        0≤(linePointDegree B U i:ℤ)-1 := by
      have h1 := (line_degree_bounds B U hU hcover i).1
      exact sub_nonneg.mpr (by exact_mod_cast h1)
    have hle := single_le_sum (f:=fun z=>(linePointDegree B U z:ℤ)-1) hn hzZ
    rw [hsum] at hle
    dsimp only at hle
    exact Or.inr (by omega)

section PlaneAvoid
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A missing set of at most three points cannot block the pencil through one
of its points when q≥4. Some line meets the missing set exactly there. -/
theorem plane_isolate_small_missing (hq : 4≤q) (plane : Plane q P)
    (M : Finset P) (hM : M.card≤3) (a : P) (ha : a∈M) :
    ∃ L∈plane.lines,L∩M={a} := by
  classical
  let pencil := plane.lines.filter (fun L=>a∈L)
  let bad := (M.erase a).biUnion (fun b=>pencil.filter (fun L=>b∈L))
  have hpc : pencil.card=q+1 := plane.degree a
  have hs (b : P) (hb : b∈M.erase a) : (pencil.filter (fun L=>b∈L)).card=1 := by
    have hne := (mem_erase.mp hb).1
    obtain ⟨L,hL,hu⟩ := plane.join a b hne.symm
    have he : pencil.filter (fun L=>b∈L)={L} := by
      ext K
      simp only [pencil,mem_filter,mem_singleton]
      constructor
      · rintro ⟨⟨hK,hKa⟩,hKb⟩
        exact hu K ⟨hK,hKa,hKb⟩
      · intro h
        subst K
        exact ⟨⟨hL.1,hL.2.1⟩,hL.2.2⟩
    rw [he,card_singleton]
  have hbad : bad.card≤2 := by
    calc
      _ ≤ ∑ b∈M.erase a,(pencil.filter (fun L=>b∈L)).card := card_biUnion_le
      _ = ∑ _b∈M.erase a,(1:ℕ) := sum_congr rfl hs
      _ ≤ 2 := by simp [card_erase_of_mem ha]; omega
  have hnot : ¬pencil⊆bad := by
    intro hs
    have hh := card_le_card hs
    omega
  simp only [subset_iff] at hnot
  push_neg at hnot
  obtain ⟨L,hLp,hLn⟩ := hnot
  have hLm : L∈plane.lines := (mem_filter.mp hLp).1
  have hLa : a∈L := (mem_filter.mp hLp).2
  refine ⟨L,hLm,?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨hbL,hbM⟩ := mem_inter.mp hb
    apply Classical.byContradiction
    intro hnb
    have hne : b≠a := fun he=>hnb (mem_singleton.mpr he)
    exact hLn (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hne,hbM⟩,
      mem_filter.mpr ⟨hLp,hbL⟩⟩)
  · intro hb
    have he : b=a := mem_singleton.mp hb
    subst b
    exact mem_inter.mpr ⟨hLa,ha⟩

end PlaneAvoid

theorem line_degree_signature_intersection (B : Spectral.Family q)
    (S : Finset (Spectral.Pt q)) (L : Finset (↥(through B S))) (z : Spectral.Pt q) :
    linePointDegree B (lineLabels B S L) z=((labelSignature B S z)∩L).card := by
  have he : (lineLabels B S L).filter (fun i=>z∈B i) =
      ((labelSignature B S z∩L).map (labelEmbedding B S)) := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiL,hiz⟩ := mem_filter.mp hi
      obtain ⟨j,hj,he⟩ := mem_map.mp hiL
      have hji : j.val=i := he
      have hjs : j∈labelSignature B S z := by simp [labelSignature,hji,hiz]
      exact mem_map.mpr ⟨j,mem_inter.mpr ⟨hjs,hj⟩,he⟩
    · intro hi
      obtain ⟨j,hj,he⟩ := mem_map.mp hi
      obtain ⟨hjs,hjL⟩ := mem_inter.mp hj
      have hji : j.val=i := he
      have hjz : z∈B j.val := by simpa [labelSignature] using hjs
      rw [hji] at hjz
      exact mem_filter.mpr ⟨mem_map.mpr ⟨j,hjL,he⟩,hjz⟩
  unfold linePointDegree
  rw [he,card_map]

theorem small_omission_signature_full (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (S : Finset (Spectral.Pt q))
    (plane : Plane q (↥(through B S)))
    (hmeet : ∀ z∈univ\S,∀ L∈plane.lines,(labelSignature B S z∩L).Nonempty)
    (hD : ∀ i j,0≤Spectral.Delta B i j)
    (z : Spectral.Pt q) (hs : ((univ : Finset (↥(through B S)))\labelSignature B S z).card≤3) :
    labelSignature B S z=univ := by
  classical
  let M := (univ : Finset (↥(through B S)))\labelSignature B S z
  by_contra hnot
  have hMne : M.Nonempty := by
    by_contra hM
    have he : M=∅ := not_nonempty_iff_eq_empty.mp hM
    apply hnot
    ext a
    constructor
    · intro _; exact mem_univ _
    · intro ha
      apply Classical.byContradiction
      intro hna
      have hm : a∈M := mem_sdiff.mpr ⟨ha,hna⟩
      rw [he] at hm
      simpa using hm
  obtain ⟨a,ha⟩ := hMne
  obtain ⟨L,hL,hiso⟩ := plane_isolate_small_missing hq plane M hs a ha
  have hLc := plane.size L hL
  have hLn : L.Nonempty := card_pos.mp (by omega)
  have hcov := recovered_line_covers B S L hLn (fun x hx=>hmeet x hx L hL)
  have hCard : (lineLabels B S L).card=q+1 := by simp [lineLabels,hLc]
  have hdeg := (actual_line_eq_degrees hq B h _ hCard hcov hD).2 z
  have hset : labelSignature B S z∩L = L\{a} := by
    ext b
    simp only [mem_inter,mem_sdiff,mem_singleton]
    have hiff : b∈L∧b∈M ↔ b=a := by
      rw [←mem_inter,hiso,mem_singleton]
    have hm : b∈M ↔ b∉labelSignature B S z := by simp [M]
    rw [hm] at hiff
    tauto
  have haL : a∈L := by
    have hh : a∈L∩M := by rw [hiso]; simp
    exact (mem_inter.mp hh).1
  rw [line_degree_signature_intersection B S L z,hset,card_sdiff (singleton_subset_iff.mpr haL),
    hLc,card_singleton] at hdeg
  omega

#print axioms actual_line_deficit_zero
#print axioms small_omission_signature_full
end DotLean003.Signed
