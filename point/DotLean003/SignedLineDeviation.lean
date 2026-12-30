import DotLean003.SignedPlaneRecovery

open Finset
open scoped BigOperators
namespace DotLean003.Signed
variable {q : ℕ}

def linePointDegree (B : Spectral.Family q) (U : Finset (Spectral.Pt q)) (z : Spectral.Pt q) : ℕ :=
  (U.filter (fun i=>z∈B i)).card

def lineFullPoints (B : Spectral.Family q) (U : Finset (Spectral.Pt q)) :
    Finset (Spectral.Pt q) :=
  univ.filter (fun z=>linePointDegree B U z=U.card)

def lineOrderedDeviation (B : Spectral.Family q) (U : Finset (Spectral.Pt q)) : ℤ :=
  ∑ ij∈orderedPairs U, devZ B ij

theorem line_degrees_count (B : Spectral.Family q) (h : Spectral.Regular q B) (U : Finset (Spectral.Pt q)) :
    (∑ z : Spectral.Pt q,linePointDegree B U z)=k q*U.card := by
  have he (z : Spectral.Pt q) : linePointDegree B U z=∑ i∈U,if z∈B i then (1:Nat) else 0 := by
    rw [←sum_filter]
    simp [linePointDegree]
  simp_rw [he]
  rw [sum_comm]
  have hi (i : Spectral.Pt q) : (∑ z : Spectral.Pt q,if z∈B i then (1:Nat) else 0)=k q := by
    rw [←sum_filter]
    have hf : univ.filter (fun z : Spectral.Pt q => z∈B i)=B i := by ext z; simp
    rw [hf]
    simp [h.uniform i]
  simp [hi,Nat.mul_comm]

theorem line_intersections_count (B : Spectral.Family q) (U : Finset (Spectral.Pt q)) :
    (∑ ij∈orderedPairs U,(B ij.1∩B ij.2).card) =
      ∑ z : Spectral.Pt q,(orderedPairs (U.filter (fun i=>z∈B i))).card := by
  have hterm (ij : Spectral.Pt q × Spectral.Pt q) : (B ij.1∩B ij.2).card =
      ∑ z : Spectral.Pt q,if z∈B ij.1∩B ij.2 then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hfilter : (univ.filter (fun z : Spectral.Pt q => z∈B ij.1∩B ij.2))=B ij.1∩B ij.2 := by ext z; simp
    rw [hfilter]
    simp
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [←sum_filter]
  have he :
      (orderedPairs U).filter (fun ij => z∈B ij.1∩B ij.2)=
      orderedPairs (U.filter (fun i=>z∈B i)) := by
    ext ij
    rcases ij with ⟨i,j⟩
    simp only [mem_filter,ordered_pair_mem,mem_inter]
    tauto
  rw [he]
  simp

theorem line_deviation_count (B : Spectral.Family q) (U : Finset (Spectral.Pt q)) :
    lineOrderedDeviation B U =
      (∑ z : Spectral.Pt q,((orderedPairs (U.filter (fun i=>z∈B i))).card:ℤ)) -
      (r q:ℤ)*((orderedPairs U).card:ℤ) := by
  unfold lineOrderedDeviation
  have hterm (ij : Spectral.Pt q × Spectral.Pt q) (hij : ij∈orderedPairs U) :
      devZ B ij=((B ij.1∩B ij.2).card:ℤ)-(r q:ℤ) := by
    rcases ij with ⟨i,j⟩
    have hn := ((ordered_pair_mem U i j).mp hij).2.2
    simp [devZ,hn]
  rw [sum_congr rfl hterm,sum_sub_distrib]
  have he : (∑ ij∈orderedPairs U,((B ij.1∩B ij.2).card:ℤ)) =
      ∑ z : Spectral.Pt q,((orderedPairs (U.filter (fun i=>z∈B i))).card:ℤ) := by
    exact_mod_cast line_intersections_count B U
  rw [he]
  simp [nsmul_eq_mul,mul_comm]

theorem line_deviation_real (B : Spectral.Family q) (U : Finset (Spectral.Pt q)) :
    (lineOrderedDeviation B U:ℝ)=2*Spectral.d B U := by
  unfold Spectral.d
  rw [←Finset.sum_product' U U (Spectral.Delta B)]
  unfold lineOrderedDeviation orderedPairs
  push_cast
  rw [sum_filter]
  have hs :
      (∑ ij∈U.product U,
       if ij.1≠ij.2 then (devZ B ij:ℝ) else 0) =
      (∑ ij∈U.product U,Spectral.Delta B ij.1 ij.2) := by
    apply sum_congr rfl
    intro ij hij
    rcases ij with ⟨i,j⟩
    by_cases he : i=j <;> simp [devZ,Spectral.Delta,he]
  rw [hs]
  change (∑ ij∈U.product U,Spectral.Delta B ij.1 ij.2) =
    2*((∑ ij∈U.product U,Spectral.Delta B ij.1 ij.2)/2)
  ring

theorem through_degree_as_signature (B : Spectral.Family q)
    (S : Finset (Spectral.Pt q)) (z : Spectral.Pt q) :
    linePointDegree B (DotLean002.through B S) z=(linkSignature B S z).card := by
  have he : (DotLean002.through B S).filter (fun i=>z∈B i)=linkSignature B S z := by
    ext i
    simp [DotLean002.through,linkSignature,insert_subset_iff,and_comm]
  exact congrArg card he

theorem fullPoints_iff (B : Spectral.Family q) (U : Finset (Spectral.Pt q))
    (z : Spectral.Pt q) : z∈lineFullPoints B U ↔ ∀ i∈U,z∈B i := by
  constructor
  · intro hz
    have hz' : (U.filter (fun i=>z∈B i)).card=U.card := (mem_filter.mp hz).2
    have he : U.filter (fun i=>z∈B i)=U :=
      eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq hz'.symm)
    intro i hi
    exact (mem_filter.mp (by rwa [he] : i∈U.filter (fun i=>z∈B i))).2
  · intro hz
    have he : U.filter (fun i=>z∈B i)=U := by
      ext i
      simp only [mem_filter]
      exact ⟨And.left,fun hi=>⟨hi,hz i hi⟩⟩
    simp [lineFullPoints,linePointDegree,he]

theorem line_degree_bounds (B : Spectral.Family q) (U : Finset (Spectral.Pt q))
    (hU : U.card=q+1) (hcover : ∀ z : Spectral.Pt q, ∃ i∈U,z∈B i)
    (z : Spectral.Pt q) : 1≤linePointDegree B U z ∧ linePointDegree B U z≤q+1 := by
  obtain ⟨i,hi,hz⟩ := hcover z
  constructor
  · exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩⟩
  · unfold linePointDegree
    rw [←hU]
    exact card_le_card (filter_subset _ _)

theorem line_noncommon_degree_bounds (B : Spectral.Family q) (U : Finset (Spectral.Pt q))
    (hU : U.card=q+1) (hcover : ∀ z : Spectral.Pt q, ∃ i∈U,z∈B i)
    (z : Spectral.Pt q) (hz : z∈univ\lineFullPoints B U) :
    1≤linePointDegree B U z ∧ linePointDegree B U z≤q := by
  have h := line_degree_bounds B U hU hcover z
  have hn : linePointDegree B U z≠q+1 := by
    intro hn
    exact (mem_sdiff.mp hz).2 (by simp [lineFullPoints,hU,hn])
  omega

/-- Exact §3.3 incidence identities for any q+1 labels covering all points.
The integer eta is the deficit of common points from r. -/
theorem line_deficit_identities (hq : 4≤q) (B : Spectral.Family q)
    (h : Spectral.Regular q B) (U : Finset (Spectral.Pt q))
    (hU : U.card=q+1) (hcover : ∀ z : Spectral.Pt q, ∃ i∈U,z∈B i) :
    let eta := (r q:ℤ)-((lineFullPoints B U).card:ℤ)
    0≤eta ∧
    (∑ z∈univ\lineFullPoints B U,((linePointDegree B U z:ℤ)-1))=1+(q:ℤ)*eta ∧
    lineOrderedDeviation B U =
      -eta*(q:ℤ)*((q:ℤ)+1)+
      ∑ z∈univ\lineFullPoints B U,(linePointDegree B U z:ℤ)*((linePointDegree B U z:ℤ)-1) := by
  classical
  let C := lineFullPoints B U
  let Z := (univ : Finset (Spectral.Pt q))\C
  let m := fun z=> (linePointDegree B U z:ℤ)
  let eta := (r q:ℤ)-(C.card:ℤ)
  have hsum : (∑ z : Spectral.Pt q,m z)=(k q:ℤ)*((q:ℤ)+1) := by
    have hh := line_degrees_count B h U
    rw [hU] at hh
    dsimp [m]
    exact_mod_cast hh
  have hsumE : (∑ z : Spectral.Pt q,(m z-1))=(k q:ℤ) := by
    rw [sum_sub_distrib,hsum]
    simp [Fintype.card_fin,nsmul_eq_mul,v]
    <;> ring
  have hfull (z : Spectral.Pt q) (hz : z∈C) : m z=(q:ℤ)+1 := by
    have hz' : linePointDegree B U z=U.card := (mem_filter.mp hz).2
    rw [hU] at hz'
    dsimp [m]
    exact_mod_cast hz'
  have hfullSum : (∑ z∈C,(m z-1))=(C.card:ℤ)*(q:ℤ) := by
    calc
      _ = ∑ z∈C,(q:ℤ) := sum_congr rfl (fun z hz=>by rw [hfull z hz]; ring)
      _ = _ := by simp [nsmul_eq_mul]
  have hg (z : Spectral.Pt q) : 0≤ m z-1 := by
    have h1 := (line_degree_bounds B U hU hcover z).1
    dsimp [m]
    exact sub_nonneg.mpr (by exact_mod_cast h1)
  have hnon : (C.card:ℤ)*(q:ℤ)≤(k q:ℤ) := by
    rw [←hfullSum,←hsumE]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun z _ _=>hg z)
  have hEta : 0≤eta := by
    apply le_of_not_gt
    intro hn
    have hc : (r q:ℤ)+1≤(C.card:ℤ) := by dsimp [eta] at hn; omega
    have hqZ : (4:ℤ)≤q := by exact_mod_cast hq
    have hm := mul_le_mul_of_nonneg_right hc (by omega : (0:ℤ)≤q)
    have hk : (k q:ℤ)=(q:ℤ)*(r q:ℤ)+1 := by unfold k; push_cast <;> rfl
    nlinarith only [hnon,hm,hk,hqZ]
  have ht := sum_sdiff (f:=fun z=>m z-1) (subset_univ C)
  change (∑ z∈Z,(m z-1))+(∑ z∈C,(m z-1))=_ at ht
  rw [hfullSum,hsumE] at ht
  have htail : (∑ z∈Z,(m z-1))=1+(q:ℤ)*eta := by
    have hk : (k q:ℤ)=(q:ℤ)*(r q:ℤ)+1 := by unfold k; push_cast <;> rfl
    dsimp [eta]
    nlinarith only [ht,hk]
  have hfullProd : (∑ z∈C,m z*(m z-1))=(C.card:ℤ)*((q:ℤ)+1)*(q:ℤ) := by
    calc
      _ = ∑ z∈C,((q:ℤ)+1)*(q:ℤ) := sum_congr rfl (fun z hz=>by rw [hfull z hz]; ring)
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  have hs := sum_sdiff (f:=fun z=>m z*(m z-1)) (subset_univ C)
  change (∑ z∈Z,m z*(m z-1))+(∑ z∈C,m z*(m z-1))=_ at hs
  rw [hfullProd] at hs
  have hd := line_deviation_count B U
  simp_rw [ordered_pair_poly] at hd
  change lineOrderedDeviation B U =
    (∑ z : Spectral.Pt q,m z*(m z-1))-(r q:ℤ)*((U.card:ℤ)*((U.card:ℤ)-1)) at hd
  rw [hU] at hd
  push_cast at hd
  change 0≤eta ∧ (∑ z∈Z,(m z-1))=1+(q:ℤ)*eta ∧
    lineOrderedDeviation B U=-eta*(q:ℤ)*((q:ℤ)+1)+∑ z∈Z,m z*(m z-1)
  refine ⟨hEta,htail,?_⟩
  dsimp [eta]
  nlinarith only [hs,hd]

/-- Lemma 3.3, doubled to work integrally: d(L) ≤ 1,
and d(L)=1 if eta=0 while d(L)≤0 if eta>0. -/
theorem actual_line_ordered_bound (hq : 4≤q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (U : Finset (Spectral.Pt q)) (hU : U.card=q+1)
    (hcover : ∀ z : Spectral.Pt q, ∃ i∈U,z∈B i) :
    let eta := (r q:ℤ)-((lineFullPoints B U).card:ℤ)
    lineOrderedDeviation B U≤2 ∧
    (eta=0 → lineOrderedDeviation B U=2) ∧
    (0<eta → lineOrderedDeviation B U≤(q:ℤ)*(1-eta)) := by
  classical
  let C := lineFullPoints B U
  let Z := (univ : Finset (Spectral.Pt q))\C
  let m := fun z=> (linePointDegree B U z:ℤ)
  let eta := (r q:ℤ)-(C.card:ℤ)
  obtain ⟨heta,hsum,hd⟩ := line_deficit_identities hq B h U hU hcover
  change 0≤eta at heta
  change (∑ z∈Z,(m z-1))=1+(q:ℤ)*eta at hsum
  change lineOrderedDeviation B U=-eta*(q:ℤ)*((q:ℤ)+1)+(∑ z∈Z,m z*(m z-1)) at hd
  have hbounds (z : Spectral.Pt q) (hz : z∈Z) : 1≤ m z ∧ m z≤(q:ℤ) := by
    obtain ⟨ha,hb⟩ := line_noncommon_degree_bounds B U hU hcover z hz
    dsimp [m]
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  have hdb : (∑ z∈Z,m z*(m z-1))≤(q:ℤ)*(1+(q:ℤ)*eta) := by
    calc
      _ ≤ ∑ z∈Z,(q:ℤ)*(m z-1) := sum_le_sum (fun z hz=>
        mul_le_mul_of_nonneg_right (hbounds z hz).2 (by have := (hbounds z hz).1; omega))
      _ = _ := by rw [←mul_sum,hsum]
  have hb : lineOrderedDeviation B U ≤ (q:ℤ)*(1-eta) := by
    nlinarith only [hd,hdb]
  have hzero (hz : eta=0) : lineOrderedDeviation B U=2 := by
    rw [hz,mul_zero,add_zero] at hsum
    have hcap (z : Spectral.Pt q) (hz : z∈Z) : m z-1≤1 := by
      have hh := single_le_sum (f:=fun z=>m z-1) (fun z hz=>by change 0≤ m z-1; exact sub_nonneg.mpr (hbounds z hz).1) hz
      rwa [hsum] at hh
    have he (z : Spectral.Pt q) (hz : z∈Z) : m z*(m z-1)=2*(m z-1) := by
      have h1 := (hbounds z hz).1
      have h2 := hcap z hz
      rcases (show m z=1 ∨ m z=2 by omega) with he|he <;> simp [he]
    rw [sum_congr rfl he,←mul_sum,hsum,hz] at hd
    simpa using hd
  change lineOrderedDeviation B U≤2 ∧ (eta=0 → lineOrderedDeviation B U=2) ∧
    (0<eta → lineOrderedDeviation B U≤(q:ℤ)*(1-eta))
  refine ⟨?_,hzero,fun _=>hb⟩
  by_cases h0 : eta=0
  · rw [hzero h0]
  · have h1 : eta≥1 := by omega
    have hqZ : 0≤(q:ℤ) := by positivity
    have hc := mul_nonpos_of_nonneg_of_nonpos hqZ (show 1-eta≤0 by omega)
    linarith only [hb,hc]

theorem actual_line_bound (hq : 4≤q)
    (B : Spectral.Family q) (h : Spectral.Regular q B)
    (U : Finset (Spectral.Pt q)) (hU : U.card=q+1)
    (hcover : ∀ z : Spectral.Pt q, ∃ i∈U,z∈B i) :
    Spectral.d B U≤1 := by
  have hI := (actual_line_ordered_bound hq B h U hU hcover).1
  have hR : (lineOrderedDeviation B U:ℝ)≤2 := by exact_mod_cast hI
  rw [line_deviation_real] at hR
  linarith

#print axioms line_deficit_identities
#print axioms actual_line_bound
end DotLean003.Signed
