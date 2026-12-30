import Mathlib
namespace DotLean001
def excessBudget (f : Nat) : Nat := 22+38*f
def squaresBudget (f : Nat) : Nat := 315+22*f+11*f*f
-- Denominator 118-n is positive for n : Fin 118. This is the exact
-- cross-multiplied integer form of the manuscript's rational inequalities.
def capacityFeasible (f h n : Nat) : Prop :=
 n*h ≤ excessBudget f ∧
 n*h*h*(118-n)+(excessBudget f-n*h)^2 ≤ squaresBudget f*(118-n)
instance (f h n : Nat) : Decidable (capacityFeasible f h n) :=
 by unfold capacityFeasible; infer_instance
def cap9 : Fin 14 → Nat := ![0,4,4,5,5,5,6,6,7,7,7,8,8,8]
def cap8 : Fin 14 → Nat := ![0,5,5,6,7,7,8,9,9,10,11,12,12,13]
def cap7 : Fin 14 → Nat := ![0,7,7,8,9,10,11,13,14,15,17,19,21,23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap9_cert : ∀ f : Fin 14, f.val>0 → ∀ n : Fin 118,
 capacityFeasible f.val 9 n.val → n.val≤cap9 f := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap8_cert : ∀ f : Fin 14, f.val>0 → ∀ n : Fin 118,
 capacityFeasible f.val 8 n.val → n.val≤cap8 f := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap7_cert : ∀ f : Fin 14, f.val>0 → ∀ n : Fin 118,
 capacityFeasible f.val 7 n.val → n.val≤cap7 f := by decide
def twiceChargeCap (f : Fin 14) : Nat :=
 if f.val = 2 then max 130 (8*cap8 f+cap7 f)
 else (if f.val≤5 then 130 else 65*cap9 f)+8*cap8 f+cap7 f
def threshold (f : Nat) : Nat := 169*(f-1)-8*f*(f-1)
theorem charge_strict_cert : ∀ f : Fin 14, 2≤f.val →
 twiceChargeCap f < threshold f.val := by decide
#print axioms cap9_cert
#print axioms cap8_cert
#print axioms cap7_cert
#print axioms charge_strict_cert
end DotLean001
