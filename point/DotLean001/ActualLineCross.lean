import DotLean001.ActualLineCorePositive
import DotLean001.BlockIntersectionBound
open Finset
open scoped BigOperators
namespace DotLean001

def crossIntersectionSum (B : Family b) (V W : Finset (Fin b)) : Nat :=
  ∑ i∈V,∑ j∈W,(B i∩B j).card

theorem linePointDegree_indicator (B : Family b) (U : Finset (Fin b)) (z : Point) :
    linePointDegree B U z=∑ i∈U,if z∈B i then (1:Nat) else 0 := by
  rw [←sum_filter]
  simp [linePointDegree]

theorem cross_intersections_double_count (B : Family b) (V W : Finset (Fin b)) :
    crossIntersectionSum B V W =
      ∑ z : Point,linePointDegree B V z*linePointDegree B W z := by
  have hterm (i j : Fin b) : (B i∩B j).card =
      ∑ z : Point,(if z∈B i then (1:Nat) else 0)*(if z∈B j then 1 else 0) := by
    have he (z : Point) : (if z∈B i then (1:Nat) else 0)*(if z∈B j then 1 else 0) =
        if z∈B i∩B j then 1 else 0 := by
      by_cases hi : z∈B i <;> by_cases hj : z∈B j <;> simp [hi,hj]
    simp_rw [he,←sum_filter]
    have hf : univ.filter (fun z : Point => z∈B i∩B j)=B i∩B j := by ext z; simp
    rw [hf]
    simp
  unfold crossIntersectionSum
  simp_rw [hterm]
  calc
    (∑ i∈V,∑ j∈W,∑ z : Point,(if z∈B i then (1:Nat) else 0)*(if z∈B j then 1 else 0)) =
       ∑ i∈V,∑ z : Point,∑ j∈W,(if z∈B i then (1:Nat) else 0)*(if z∈B j then 1 else 0) := by
         apply sum_congr rfl
         intro i hi
         rw [sum_comm]
    _ = ∑ z : Point,∑ i∈V,∑ j∈W,(if z∈B i then (1:Nat) else 0)*(if z∈B j then 1 else 0) := by rw [sum_comm]
    _ = ∑ z : Point,linePointDegree B V z*linePointDegree B W z := by
      apply sum_congr rfl
      intro z hz
      simp only [linePointDegree_indicator,←mul_sum,←sum_mul]

theorem linePointDegree_split (B : Family b) (Q U : Finset (Fin b))
    (hU : U⊆Q) (z : Point) :
    linePointDegree B Q z=linePointDegree B (Q\U) z+linePointDegree B U z := by
  simp only [linePointDegree_indicator]
  exact (sum_sdiff hU).symm

theorem actual_triple_degree_through_ge4 (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (z : Point) (hz : z∉S) :
    4≤linePointDegree B (through B S) z := by
  rw [line_degree_as_signature_intersection B S _ (Subset.rfl) z,
      inter_eq_right.mpr (signature_subset B S z)]
  exact triple_min B h _ (by rw [card_insert_of_not_mem hz,hs])

theorem cross_numerical_pair (a b r : Nat) (ha : 4≤a+r) (hb : 4≤b+r) :
    4≤a*b+r := by
  by_cases hr : 4≤r
  · omega
  · have hbp : 1≤b := by omega
    have hh : a≤a*b := by simpa using Nat.mul_le_mul_left a hbp
    omega

theorem common_four_degree_sum (B : Family b) (h : IsCovering B)
    (U : Finset (Fin b)) (C : Finset Point) (hC : C.card=4)
    (hcontain : ∀ i∈U,C⊆B i) :
    (∑ x∈univ\C,linePointDegree B U x)=36*U.card := by
  have htot := line_degrees_count B h U
  have hin (x : Point) (hx : x∈C) : linePointDegree B U x=U.card := by
    unfold linePointDegree
    have hh : U.filter (fun i=>x∈B i)=U := by
      ext i
      simp only [mem_filter]
      exact ⟨And.left,fun hi=>⟨hi,hcontain i hi hx⟩⟩
    rw [hh]
  have hh := sum_sdiff (f:=linePointDegree B U) (subset_univ C)
  rw [htot,sum_congr rfl hin] at hh
  simp [hC,nsmul_eq_mul] at hh
  omega

theorem actual_cross_intersection_bound (B : Family b) (h : IsCovering B)
    (S T C : Finset Point) (hs : S.card=2) (ht : T.card=2) (hc : C.card=4)
    (hSC : S⊆C) (hTC : T⊆C)
    (hcontain : ∀ i∈through B S∩through B T,C⊆B i) :
    464 ≤ crossIntersectionSum B ((through B S)\(through B S∩through B T))
        ((through B T)\(through B S∩through B T))+
      36*(through B S∩through B T).card := by
  let Q := through B S
  let R := through B T
  let U := Q∩R
  let V := Q\U
  let W := R\U
  let Z := univ\C
  have hZ : Z.card=116 := by
    unfold Z; rw [card_sdiff (subset_univ C),hc]; norm_num
  have hbound (x : Point) (hx : x∈Z) :
      4≤linePointDegree B V x*linePointDegree B W x+linePointDegree B U x := by
    have hxC := (mem_sdiff.mp hx).2
    have hxS : x∉S := fun hx=>hxC (hSC hx)
    have hxT : x∉T := fun hx=>hxC (hTC hx)
    have hq := actual_triple_degree_through_ge4 B h S hs x hxS
    have hr := actual_triple_degree_through_ge4 B h T ht x hxT
    have heQ := linePointDegree_split B Q U inter_subset_left x
    have heR := linePointDegree_split B R U inter_subset_right x
    change 4≤linePointDegree B Q x at hq
    change 4≤linePointDegree B R x at hr
    rw [heQ] at hq
    rw [heR] at hr
    exact cross_numerical_pair _ _ _ hq hr
  have hh : (∑ _x∈Z,(4:Nat)) ≤
      ∑ x∈Z,(linePointDegree B V x*linePointDegree B W x+linePointDegree B U x) :=
      sum_le_sum hbound
  rw [sum_add_distrib] at hh
  have hu := common_four_degree_sum B h U C hc hcontain
  change (∑ x∈Z,linePointDegree B U x)=36*U.card at hu
  rw [hu] at hh
  simp [hZ] at hh
  have hsum : (∑ x∈Z,linePointDegree B V x*linePointDegree B W x) ≤
      ∑ x : Point,linePointDegree B V x*linePointDegree B W x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [←cross_intersections_double_count B V W] at hsum
  change 464≤crossIntersectionSum B V W+36*U.card
  omega

theorem actual_cross_sides_disjoint (Q R : Finset (Fin b)) :
    Disjoint (Q\(Q∩R)) (R\(Q∩R)) := by
  rw [disjoint_left]
  intro x hx hy
  exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)

theorem type_a_neighbor_positive (B : Family 120) (h : IsCovering B)
    (S T C : Finset Point) (hs : S.card=2) (ht : T.card=2) (hc : C.card=4)
    (hSC : S⊆C) (hTC : T⊆C) (hS : (through B S).card=13)
    (hU : (through B S∩through B T).card=12)
    (hcontain : ∀ i∈through B S∩through B T,C⊆B i) : 13<(through B T).card := by
  by_contra! hn
  have hmin := pair_min B h T ht
  have hT : (through B T).card=13 := by omega
  let Q := through B S
  let R := through B T
  let U := Q∩R
  let V := Q\U
  let W := R\U
  have hcV : V.card=1 := by unfold V; rw [card_sdiff inter_subset_left,hS,hU]
  have hcW : W.card=1 := by unfold W; rw [card_sdiff inter_subset_right,hT,hU]
  have hdisj := actual_cross_sides_disjoint Q R
  have hbound (i : Fin 120) (hi : i∈V) : (∑ j∈W,(B i∩B j).card)≤26 := by
    have hh : (∑ j∈W,(B i∩B j).card)≤∑ _j∈W,(26:Nat) := by
      apply sum_le_sum
      intro j hj
      exact actual_block_intersection_le_26 B h i j (by intro he; subst j; exact disjoint_left.mp hdisj hi hj)
    simpa [hcW] using hh
  have hh : crossIntersectionSum B V W≤∑ _i∈V,(26:Nat) := by
    unfold crossIntersectionSum
    exact sum_le_sum hbound
  have hmax : crossIntersectionSum B V W≤26 := by simpa [hcV] using hh
  have hcross := actual_cross_intersection_bound B h S T C hs ht hc hSC hTC hcontain
  change 464≤crossIntersectionSum B V W+36*U.card at hcross
  change U.card=12 at hU
  omega
#print axioms actual_cross_intersection_bound
#print axioms type_a_neighbor_positive
end DotLean001
