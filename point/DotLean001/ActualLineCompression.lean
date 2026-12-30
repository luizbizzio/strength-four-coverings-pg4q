import DotLean001.ActualLineMoments
import DotLean001.GlobalActual
import DotLean001.LinkSpectralBound
open Finset Matrix
open scoped BigOperators
namespace DotLean001
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem compression_A_rational (A B C : ℝ)
    (ha : A≤34)
    (hup : A*(1/2)^2+2*B*(1/2)+C ≤ 13*(12*(1/2)^2+2))
    (hlo : -13*(12*(-(1/3))^2+2) ≤ A*(-(1/3))^2+2*B*(-(1/3))+C) :
    A+2*B+C<156 := by linarith

theorem compression_B_rational (A B C : ℝ)
    (ha : A≤48)
    (hup : A*(3/4)^2+2*B*(3/4)+C ≤ 13*(11*(3/4)^2+3))
    (hlo : -13*(11*(-(3/8))^2+3) ≤ A*(-(3/8))^2+2*B*(-(3/8))+C) :
    A+2*B+C<176 := by linarith

def rectDevSum (M : ι→ι→ℝ) (U V : Finset ι) : ℝ :=
  ∑ i∈U,∑ j∈V,M i j

def linearIndicators (U V : Finset ι) (s : ℝ) : ι→ℝ :=
  fun i=>s*indicatorReal U i+indicatorReal V i

def bilinearFin (M : ι→ι→ℝ) (u v : ι→ℝ) : ℝ :=
  ∑ i,∑ j,M i j*u i*v j

theorem bilinear_fin_indicators (M : ι→ι→ℝ) (U V : Finset ι) :
    bilinearFin M (indicatorReal U) (indicatorReal V)=rectDevSum M U V := by
  unfold bilinearFin indicatorReal rectDevSum
  have hterm (i j : ι) :
      M i j * (if i∈U then (1:ℝ) else 0) * (if j∈V then (1:ℝ) else 0) =
      if i∈U then (if j∈V then M i j else 0) else 0 := by
    by_cases hi : i∈U <;> by_cases hj : j∈V <;> simp [hi,hj]
  simp_rw [hterm]
  have hs (i : ι) : (∑ j : ι,if i∈U then (if j∈V then M i j else 0) else 0) =
       if i∈U then ∑ j∈V,M i j else 0 := by
    by_cases hi : i∈U
    · simp [hi,←sum_filter]
    · simp [hi]
  simp_rw [hs,←sum_filter]
  simp

theorem quad_linear_indicators (M : ι→ι→ℝ) (hM : ∀ i j,M i j=M j i)
    (U V : Finset ι) (s : ℝ) :
    quad M (linearIndicators U V s) =
      rectDevSum M U U*s^2+2*rectDevSum M U V*s+rectDevSum M V V := by
  have hterm (i j : ι) :
      M i j * linearIndicators U V s i * linearIndicators U V s j =
      s^2*(M i j*indicatorReal U i*indicatorReal U j)+
      s*(M i j*indicatorReal U i*indicatorReal V j)+
      s*(M i j*indicatorReal V i*indicatorReal U j)+
      M i j*indicatorReal V i*indicatorReal V j := by
    unfold linearIndicators
    ring
  unfold quad
  simp_rw [hterm,sum_add_distrib,←mul_sum]
  change s^2*bilinearFin M (indicatorReal U) (indicatorReal U)+
      s*bilinearFin M (indicatorReal U) (indicatorReal V)+
      s*bilinearFin M (indicatorReal V) (indicatorReal U)+
      bilinearFin M (indicatorReal V) (indicatorReal V)=_
  rw [bilinear_fin_indicators,bilinear_fin_indicators,bilinear_fin_indicators,bilinear_fin_indicators]
  have hv : rectDevSum M V U=rectDevSum M U V := by
    unfold rectDevSum
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    exact hM j i
  rw [hv]
  ring

theorem normSq_linear_indicators (U V : Finset ι) (hUV : Disjoint U V) (s : ℝ) :
    normSq (linearIndicators U V s)=(U.card:ℝ)*s^2+(V.card:ℝ) := by
  have hterm (i : ι) : (linearIndicators U V s i)^2=
      s^2*(indicatorReal U i)^2+(indicatorReal V i)^2 := by
    unfold linearIndicators indicatorReal
    by_cases hi : i∈U
    · have hn : i∉V := fun hv=>disjoint_left.mp hUV hi hv
      simp [hi,hn]
    · simp [hi]
  unfold normSq
  simp_rw [hterm,sum_add_distrib,←mul_sum]
  change s^2*normSq (indicatorReal U)+normSq (indicatorReal V)=_
  rw [normSq_indicator,normSq_indicator]
  ring

theorem rect_dev_eq_ordered (B : Family b) (U : Finset (Fin b)) :
    rectDevSum (blockDeviationMatrix B) U U=(lineOrderedDeviation B U:ℝ) := by
  unfold rectDevSum
  rw [←Finset.sum_product' U U (blockDeviationMatrix B)]
  unfold lineOrderedDeviation orderedPairs
  push_cast
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  rcases q with ⟨i,j⟩
  by_cases he : i=j <;> simp [blockDeviationMatrix,orderedBlockDev,he]

theorem actual_link_compression_inputs (B : Family 120) (h : IsCovering B)
    (U V : Finset (Fin 120)) (hUV : Disjoint U V) (s : ℝ) :
    let A := rectDevSum (blockDeviationMatrix B) U U;
    let K := rectDevSum (blockDeviationMatrix B) U V;
    let C := rectDevSum (blockDeviationMatrix B) V V;
    (-13 : ℝ)*((U.card:ℝ)*s^2+(V.card:ℝ)) ≤ A*s^2+2*K*s+C ∧
      A*s^2+2*K*s+C ≤ 13*((U.card:ℝ)*s^2+(V.card:ℝ)) := by
  have hh := actual_block_quadratic_bound B h (linearIndicators U V s)
  rw [normSq_linear_indicators U V hUV s,
    quad_linear_indicators _ (block_deviation_symmetric B) U V s] at hh
  exact hh

theorem indicator_union_eq_linear (U V : Finset ι) (hUV : Disjoint U V) :
    indicatorReal (U∪V)=linearIndicators U V 1 := by
  funext i
  unfold linearIndicators indicatorReal
  by_cases hi : i∈U
  · have hn : i∉V := fun hv=>disjoint_left.mp hUV hi hv
    simp [hi,hn]
  · simp [hi]

theorem actual_link_decomp_deviation (B : Family 120)
    (S : Finset Point) (U V : Finset (Fin 120)) (hUV : Disjoint U V)
    (hu : U∪V=through B S) :
    (orderedLinkDeviation B S:ℝ)=
      rectDevSum (blockDeviationMatrix B) U U+
      2*rectDevSum (blockDeviationMatrix B) U V+
      rectDevSum (blockDeviationMatrix B) V V := by
  have h := quad_linear_indicators (blockDeviationMatrix B) (block_deviation_symmetric B) U V 1
  rw [←indicator_union_eq_linear U V hUV,hu,quad_indicator] at h
  change rectDevSum (blockDeviationMatrix B) (through B S) (through B S)=_ at h
  rw [rect_dev_eq_ordered] at h
  have he : lineOrderedDeviation B (through B S)=orderedLinkDeviation B S := by
    unfold lineOrderedDeviation orderedLinkDeviation
    apply sum_congr rfl
    intro q hq
    rcases q with ⟨i,j⟩
    have hn := ((ordered_pair_mem (through B S) i j).mp hq).2.2
    simp [orderedBlockDev,hn]
  rw [he] at h
  simpa using h

theorem actual_compression_A (B : Family 120) (h : IsCovering B) (S : Finset Point)
    (U V : Finset (Fin 120)) (hUV : Disjoint U V) (hu : U∪V=through B S)
    (hcU : U.card=12) (hcV : V.card=2) (hline : lineOrderedDeviation B U≤34) :
    orderedLinkDeviation B S<156 := by
  have hup := (actual_link_compression_inputs B h U V hUV (1/2)).2
  have hlo := (actual_link_compression_inputs B h U V hUV (-(1/3))).1
  rw [hcU,hcV] at hup hlo
  have ha : rectDevSum (blockDeviationMatrix B) U U≤34 := by
    rw [rect_dev_eq_ordered]
    exact_mod_cast hline
  have hbound := compression_A_rational _ _ _ ha (by simpa using hup) (by simpa using hlo)
  rw [←actual_link_decomp_deviation B S U V hUV hu] at hbound
  exact_mod_cast hbound

theorem actual_compression_B (B : Family 120) (h : IsCovering B) (S : Finset Point)
    (U V : Finset (Fin 120)) (hUV : Disjoint U V) (hu : U∪V=through B S)
    (hcU : U.card=11) (hcV : V.card=3) (hline : lineOrderedDeviation B U≤48) :
    orderedLinkDeviation B S<176 := by
  have hup := (actual_link_compression_inputs B h U V hUV (3/4)).2
  have hlo := (actual_link_compression_inputs B h U V hUV (-(3/8))).1
  rw [hcU,hcV] at hup hlo
  have ha : rectDevSum (blockDeviationMatrix B) U U≤48 := by
    rw [rect_dev_eq_ordered]
    exact_mod_cast hline
  have hbound := compression_B_rational _ _ _ ha (by simpa using hup) (by simpa using hlo)
  rw [←actual_link_decomp_deviation B S U V hUV hu] at hbound
  exact_mod_cast hbound
#print axioms actual_compression_A
#print axioms actual_compression_B
end DotLean001
