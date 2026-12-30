import DotLean001.LinkMoment
import DotLean001.GlobalSignedCount
open Finset
open scoped BigOperators
namespace DotLean001

def linePointDegree (B : Family b) (U : Finset (Fin b)) (z : Point) : Nat :=
  (U.filter (fun i => z ∈ B i)).card

def linePointCount (B : Family b) (U : Finset (Fin b)) (r : Nat) : Nat :=
  (univ.filter (fun z : Point => linePointDegree B U z=r)).card

def lineOrderedDeviation (B : Family b) (U : Finset (Fin b)) : ℤ :=
  ∑ q∈orderedPairs U, orderedBlockDev B q

theorem line_degrees_count (B : Family b) (h : IsCovering B) (U : Finset (Fin b)) :
    (∑ z : Point,linePointDegree B U z)=40*U.card := by
  have he (z : Point) : linePointDegree B U z=∑ i∈U,if z∈B i then (1:Nat) else 0 := by
    rw [←sum_filter]
    simp [linePointDegree]
  simp_rw [he]
  rw [sum_comm]
  have hi (i : Fin b) : (∑ z : Point,if z∈B i then (1:Nat) else 0)=40 := by
    rw [←sum_filter]
    have hf : univ.filter (fun z : Point => z∈B i)=B i := by ext z; simp
    rw [hf]
    simp [h.1 i]
  simp [hi,Nat.mul_comm]

theorem line_intersections_count (B : Family b) (U : Finset (Fin b)) :
    (∑ q∈orderedPairs U,(B q.1∩B q.2).card) =
      ∑ z : Point,(orderedPairs (U.filter (fun i=>z∈B i))).card := by
  have hterm (q : Fin b × Fin b) : (B q.1∩B q.2).card =
      ∑ z : Point,if z∈B q.1∩B q.2 then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hfilter : (univ.filter (fun z : Point => z∈B q.1∩B q.2))=B q.1∩B q.2 := by ext z; simp
    rw [hfilter]
    simp
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [←sum_filter]
  have he :
      (orderedPairs U).filter (fun q => z∈B q.1∩B q.2)=
      orderedPairs (U.filter (fun i=>z∈B i)) := by
    ext q
    rcases q with ⟨i,j⟩
    simp only [mem_filter,ordered_pair_mem,mem_inter]
    tauto
  rw [he]
  simp

theorem line_deviation_count (B : Family b) (U : Finset (Fin b)) :
    lineOrderedDeviation B U =
      (∑ z : Point,((orderedPairs (U.filter (fun i=>z∈B i))).card:ℤ)) -
      13*((orderedPairs U).card:ℤ) := by
  unfold lineOrderedDeviation
  have hterm (q : Fin b × Fin b) (hq : q∈orderedPairs U) :
      orderedBlockDev B q=((B q.1∩B q.2).card:ℤ)-13 := by
    rcases q with ⟨i,j⟩
    have hn := ((ordered_pair_mem U i j).mp hq).2.2
    simp [orderedBlockDev,hn]
  rw [sum_congr rfl hterm,sum_sub_distrib]
  have he : (∑ q∈orderedPairs U,((B q.1∩B q.2).card:ℤ)) =
      ∑ z : Point,((orderedPairs (U.filter (fun i=>z∈B i))).card:ℤ) := by
    exact_mod_cast line_intersections_count B U
  rw [he]
  simp [nsmul_eq_mul,mul_comm]

theorem line_degree_bounds (B : Family b) (U : Finset (Fin b)) (hU : U.card=4)
    (hcover : ∀ z : Point, ∃ i∈U,z∈B i) (z : Point) :
    1≤linePointDegree B U z ∧ linePointDegree B U z≤4 := by
  obtain ⟨i,hi,hz⟩ := hcover z
  constructor
  · exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩⟩
  · unfold linePointDegree
    rw [←hU]
    exact card_le_card (filter_subset _ _)

theorem line_degree_integer_moments (B : Family b) (h : IsCovering B) (U : Finset (Fin b))
    (hU : U.card=4) (hcover : ∀ z : Point, ∃ i∈U,z∈B i) :
    (linePointCount B U 2:ℤ)+2*(linePointCount B U 3:ℤ)+3*(linePointCount B U 4:ℤ)=40 ∧
    lineOrderedDeviation B U=4-2*((linePointCount B U 2:ℤ)+(linePointCount B U 3:ℤ)) := by
  let deg := linePointDegree B U
  have hsum : (∑ z : Point,(deg z:ℤ))=160 := by
    have hh := line_degrees_count B h U
    rw [hU] at hh
    exact_mod_cast hh
  have hcount (j : Nat) : (∑ z : Point, if deg z=j then (1:ℤ) else 0)=(linePointCount B U j:ℤ) := by
    rw [←sum_filter]
    simp [linePointCount,deg,nsmul_eq_mul]
  have hrep (z : Point) : (deg z:ℤ)-1 =
      (if deg z=2 then 1 else 0)+2*(if deg z=3 then 1 else 0)+3*(if deg z=4 then 1 else 0) := by
    have hb := line_degree_bounds B U hU hcover z
    change 1≤deg z ∧ deg z≤4 at hb
    rcases (show deg z=1 ∨ deg z=2 ∨ deg z=3 ∨ deg z=4 by omega) with hd|hd|hd|hd <;> norm_num [hd]
  have hs := sum_congr (rfl : (univ : Finset Point)=univ) (fun z _ => hrep z)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,hcount,hsum] at hs
  norm_num at hs
  constructor
  · omega
  · have hm (z : Point) :
      ((orderedPairs (U.filter (fun i=>z∈B i))).card:ℤ) =
      4*((deg z:ℤ)-1)-2*((if deg z=2 then 1 else 0)+(if deg z=3 then 1 else 0)) := by
      have hb := line_degree_bounds B U hU hcover z
      change 1≤deg z ∧ deg z≤4 at hb
      rw [ordered_pairs_card]
      change ((deg z*(deg z-1):Nat):ℤ)=_
      rcases (show deg z=1 ∨ deg z=2 ∨ deg z=3 ∨ deg z=4 by omega) with hd|hd|hd|hd <;> norm_num [hd]
    rw [line_deviation_count]
    simp_rw [hm]
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,hcount,hsum,ordered_pairs_card,hU]
    norm_num <;> ring

theorem actual_line_bound (B : Family b) (h : IsCovering B) (U : Finset (Fin b))
    (hU : U.card=4) (hcover : ∀ z : Point, ∃ i∈U,z∈B i) :
    lineOrderedDeviation B U≤2 ∧
    (0<linePointCount B U 3 → lineOrderedDeviation B U≤0) := by
  obtain ⟨hm,hd⟩ := line_degree_integer_moments B h U hU hcover
  have h2 : (0:ℤ)≤linePointCount B U 2 := by positivity
  have h3 : (0:ℤ)≤linePointCount B U 3 := by positivity
  constructor <;> omega

theorem line_zero_three_counts (B : Family b) (h : IsCovering B) (U : Finset (Fin b))
    (hU : U.card=4) (hcover : ∀ z : Point, ∃ i∈U,z∈B i)
    (hc : 0<linePointCount B U 3) (hd : lineOrderedDeviation B U=0) :
    linePointCount B U 2=0 ∧ linePointCount B U 3=2 ∧ linePointCount B U 4=12 := by
  obtain ⟨hm,hs⟩ := line_degree_integer_moments B h U hU hcover
  omega
#print axioms actual_line_bound
#print axioms line_zero_three_counts
end DotLean001
