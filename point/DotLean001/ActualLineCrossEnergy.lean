import DotLean001.ActualLineCross
open Finset
open scoped BigOperators
namespace DotLean001

def crossPositiveEnergy (B : Family b) (V W : Finset (Fin b)) : ℤ :=
    ∑ i∈V,∑ j∈W,if 2≤orderedBlockDev B (i,j) then
      orderedBlockDev B (i,j)*(orderedBlockDev B (i,j)-1) else 0

theorem actual_cross_energy_lower (B : Family b) (h : IsCovering B)
    (S T C : Finset Point) (hs : S.card=2) (ht : T.card=2) (hc : C.card=4)
    (hSC : S⊆C) (hTC : T⊆C) (hS : (through B S).card=13)
    (hT : (through B T).card=13)
    (hU : (through B S∩through B T).card=11)
    (hcontain : ∀ i∈through B S∩through B T,C⊆B i) :
    48≤crossPositiveEnergy B ((through B S)\(through B S∩through B T))
      ((through B T)\(through B S∩through B T)) := by
  let Q := through B S
  let R := through B T
  let U := Q∩R
  let V := Q\U
  let W := R\U
  have hcV : V.card=2 := by unfold V; rw [card_sdiff inter_subset_left,hS,hU]
  have hcW : W.card=2 := by unfold W; rw [card_sdiff inter_subset_right,hT,hU]
  have hdisj := actual_cross_sides_disjoint Q R
  have hcross := actual_cross_intersection_bound B h S T C hs ht hc hSC hTC hcontain
  change 464≤crossIntersectionSum B V W+36*U.card at hcross
  change U.card=11 at hU
  have hsum : 68≤crossIntersectionSum B V W := by omega
  have hsumZ : (68:ℤ)≤∑ i∈V,∑ j∈W,((B i∩B j).card:ℤ) := by
    exact_mod_cast hsum
  have hdev (i : Fin b) (hi : i∈V) (j : Fin b) (hj : j∈W) :
      orderedBlockDev B (i,j)=((B i∩B j).card:ℤ)-13 := by
    have hne : i≠j := by intro he; subst j; exact disjoint_left.mp hdisj hi hj
    simp [orderedBlockDev,hne]
  have hd : (∑ i∈V,∑ j∈W,orderedBlockDev B (i,j)) =
      (∑ i∈V,∑ j∈W,((B i∩B j).card:ℤ))-52 := by
    have he (i : Fin b) (hi : i∈V) :
        (∑ j∈W,orderedBlockDev B (i,j))=
          (∑ j∈W,((B i∩B j).card:ℤ))-26 := by
      rw [sum_congr rfl (fun j hj=>hdev i hi j hj),sum_sub_distrib]
      simp [hcW,nsmul_eq_mul]
    rw [sum_congr rfl he,sum_sub_distrib]
    simp [hcV,nsmul_eq_mul]
  have hl : (16:ℤ)≤∑ i∈V,∑ j∈W,orderedBlockDev B (i,j) := by omega
  have hh : (∑ i∈V,∑ j∈W,(8*orderedBlockDev B (i,j)-20))≤crossPositiveEnergy B V W := by
    unfold crossPositiveEnergy
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    exact cross_edge_triangular _
  have he :
      (∑ i∈V,∑ j∈W,(8*orderedBlockDev B (i,j)-20)) =
       8*(∑ i∈V,∑ j∈W,orderedBlockDev B (i,j))-80 := by
    simp only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hcV,hcW]
    norm_num
  rw [he] at hh
  change 48≤crossPositiveEnergy B V W
  omega
#print axioms actual_cross_energy_lower
end DotLean001
