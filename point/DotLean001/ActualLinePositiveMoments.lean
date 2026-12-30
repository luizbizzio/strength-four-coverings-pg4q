import DotLean001.CapacityFromMoments
import DotLean001.CapacityTable
import DotLean001.LinkSpectralBound
import DotLean001.TightProfile
open Finset
open scoped BigOperators
namespace DotLean001

def pointPairExcess (B : Family b) (S : Finset Point) : Nat :=
    (through B S).card-13

def highSignaturePoints (B : Family b) (S : Finset Point) (g : Nat) : Finset Point :=
    (univ\S).filter (fun z=>g≤signatureExcess B S z)

theorem point_pair_excess_bounded (B : Family 120) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) : pointPairExcess B S≤13 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<S.card by omega)
  have hS : ({x,y}:Finset Point)=S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    · simp [hs,hxy]
  rw [←hS]
  exact pair_excess_le_13 B h (by omega) y x hxy

theorem actual_positive_moment_bound (B : Family 120) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) :
    (∑ z∈univ\S,signatureExcess B S z)=excessBudget (pointPairExcess B S) ∧
    (∑ z∈univ\S,(signatureExcess B S z)^2) ≤ squaresBudget (pointPairExcess B S) := by
  constructor
  · exact triple_excess_sum B h S hs
  · let f := pointPairExcess B S
    have hn := pair_min B h S hs
    have hf : ((f:Nat):ℤ)=((through B S).card:ℤ)-13 := by unfold f pointPairExcess; rw [Nat.cast_sub hn]; norm_num
    have hmoment := ordered_link_second_moment B h S hs
    rw [←hf] at hmoment
    have hcast (z : Point) (hz : z∈univ\S) :
        (((linkSignature B S z).card:ℤ)-4)^2=((signatureExcess B S z:Nat):ℤ)^2 := by
      have h3 : 4≤(linkSignature B S z).card := triple_min B h _ (by rw [card_insert_of_not_mem (mem_sdiff.mp hz).2,hs])
      unfold signatureExcess
      rw [Nat.cast_sub h3,Nat.cast_ofNat]
    rw [sum_congr rfl hcast] at hmoment
    have hq := actual_link_deviation_le B h S
    have hqZ : orderedLinkDeviation B S≤13*((through B S).card:ℤ) := by exact_mod_cast hq
    have hnZ : ((through B S).card:ℤ)=f+13 := by omega
    rw [hnZ] at hqZ
    have hsq : (∑ z∈univ\S,((signatureExcess B S z:Nat):ℤ)^2)≤315+22*(f:ℤ)+11*(f:ℤ)^2 := by
      nlinarith only [hmoment,hqZ]
    have hsq' : (∑ z∈univ\S,((signatureExcess B S z:Nat):ℤ)^2)≤((squaresBudget f:Nat):ℤ) := by
      simp only [squaresBudget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      nlinarith only [hsq]
    exact_mod_cast hsq'

theorem actual_capacity_feasible (B : Family 120) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (k : Nat) (hk : 7≤k) :
    let f := pointPairExcess B S
    let n := (highSignaturePoints B S k).card
    n<118 ∧ capacityFeasible f k n := by
  let f := pointPairExcess B S
  let n := (highSignaturePoints B S k).card
  let D := excessBudget f
  let M := squaresBudget f
  let g : Point→ℝ := fun z=>signatureExcess B S z
  have hs118 : (univ\S).card=118 := by
    rw [card_sdiff (subset_univ S),hs]
    norm_num
  have hf13 := point_pair_excess_bounded B h S hs
  have hDlt : D<118*k := by unfold D excessBudget; change f≤13 at hf13; omega
  obtain ⟨hD,hM⟩ := actual_positive_moment_bound B h S hs
  have hDR : (∑ z∈univ\S,g z)=(D:ℝ) := by
    change (∑ z∈univ\S,((signatureExcess B S z:Nat):ℝ)) =
      ((excessBudget (pointPairExcess B S)):ℝ)
    exact_mod_cast hD
  have hMR : (∑ z∈univ\S,(g z)^2)≤(M:ℝ) := by
    change (∑ z∈univ\S,((signatureExcess B S z:Nat):ℝ)^2) ≤
      ((squaresBudget (pointPairExcess B S)):ℝ)
    exact_mod_cast hM
  have hmean : (D:ℝ)<118*(k:ℝ) := by exact_mod_cast hDlt
  have hnonneg : ∀ z∈univ\S,0≤g z := by intro z hz; dsimp [g]; positivity
  have hnum := capacity_from_moments _ g (D:ℝ) (M:ℝ) (k:ℝ) hs118 hDR hMR hnonneg hmean
  have hnmap : (univ\S).filter (fun z=>(k:ℝ)≤g z)=highSignaturePoints B S k := by
    ext z
    simp only [highSignaturePoints,mem_filter,g]
    exact ⟨fun ⟨hz,hh⟩=>⟨hz,by exact_mod_cast hh⟩,fun ⟨hz,hh⟩=>⟨hz,by exact_mod_cast hh⟩⟩
  dsimp only at hnum
  rw [hnmap] at hnum
  change (n:ℝ)*(k:ℝ)≤(D:ℝ) ∧ (n:ℝ)<118 ∧
    (n:ℝ)*(k:ℝ)^2*(118-(n:ℝ))+((D:ℝ)-(n:ℝ)*(k:ℝ))^2≤(M:ℝ)*(118-(n:ℝ)) at hnum
  have hnk : n*k≤D := by exact_mod_cast hnum.1
  have hn118 : n<118 := by exact_mod_cast hnum.2.1
  have hcross : ((n*k*k*(118-n)+(D-n*k)^2:Nat):ℝ)≤((M*(118-n):Nat):ℝ) := by
    push_cast [Nat.cast_sub hnk,Nat.cast_sub hn118.le]
    nlinarith only [hnum.2.2]
  exact ⟨hn118,hnk,by exact_mod_cast hcross⟩

theorem actual_positive_capacity_counts (B : Family 120) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (hp : 13<(through B S).card) :
    ∃ f : Fin 14, f.val=pointPairExcess B S ∧ f.val>0 ∧
      (highSignaturePoints B S 9).card≤cap9 f ∧
      (highSignaturePoints B S 8).card≤cap8 f ∧
      (highSignaturePoints B S 7).card≤cap7 f := by
  let f : Fin 14 := ⟨pointPairExcess B S,by have := point_pair_excess_bounded B h S hs; omega⟩
  have hf : f.val>0 := by dsimp [f,pointPairExcess]; omega
  obtain ⟨h9,h9f⟩ := actual_capacity_feasible B h S hs 9 (by decide)
  obtain ⟨h8,h8f⟩ := actual_capacity_feasible B h S hs 8 (by decide)
  obtain ⟨h7,h7f⟩ := actual_capacity_feasible B h S hs 7 (by decide)
  exact ⟨f,rfl,hf,
    cap9_cert f hf ⟨_,h9⟩ h9f,
    cap8_cert f hf ⟨_,h8⟩ h8f,
    cap7_cert f hf ⟨_,h7⟩ h7f⟩

theorem actual_excess_ge_two_strict (B : Family 120) (h : IsCovering B) (S : Finset Point)
    (hs : S.card=2) (f : Fin 14) (hf : f.val=pointPairExcess B S) (hf2 : 2≤f.val)
    (j2 : ℝ) (hj2 : j2≤twiceChargeCap f) :
    (orderedLinkDeviation B S:ℝ)+j2 < 182*(f.val:ℝ)-8*(f.val:ℝ)*((f.val:ℝ)-1) := by
  have hmin := pair_min B h S hs
  have hh : ((through B S).card:ℝ)=f.val+13 := by
    have he : (through B S).card=pointPairExcess B S+13 := by unfold pointPairExcess; omega
    rw [←hf] at he
    exact_mod_cast he
  have hpsd := actual_link_deviation_le B h S
  rw [hh] at hpsd
  have hcert := charge_strict_cert f hf2
  have hf13 : f.val≤13 := by omega
  have hsafe : 8*f.val*(f.val-1)≤169*(f.val-1) :=
    Nat.mul_le_mul_right (f.val-1) (by omega : 8*f.val≤169)
  have hth : (threshold f.val:ℝ)=169*((f.val:ℝ)-1)-8*(f.val:ℝ)*((f.val:ℝ)-1) := by
    unfold threshold
    push_cast [Nat.cast_sub hsafe,Nat.cast_sub (by omega : 1≤f.val)]
    ring
  have hcertr : (twiceChargeCap f:ℝ)<(threshold f.val:ℝ) := by exact_mod_cast hcert
  rw [hth] at hcertr
  nlinarith only [hpsd,hj2,hcertr]
#print axioms actual_positive_moment_bound
#print axioms actual_positive_capacity_counts
#print axioms actual_excess_ge_two_strict
end DotLean001
