import DotLean001.TernaryEncoding
open Finset
namespace DotLean001
def sigDigits (S : Sig) : List Int :=
 (List.finRange 13).map (fun i => if i∈S then 1 else 0)
def sigCode (S : Sig) : Nat := ternaryCode (sigDigits S)

theorem sig_digits_length (S : Sig) : (sigDigits S).length=13 := by simp [sigDigits]
theorem sig_digits_valid (S : Sig) : ∀ a∈sigDigits S, 0≤a ∧ a<3 := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  split <;> norm_num

theorem sig_code_inj : Function.Injective sigCode := by
  intro A B h
  have he : sigDigits A=sigDigits B := ternaryCode_inj _ _
    (by rw [sig_digits_length,sig_digits_length])
    (sig_digits_valid A) (sig_digits_valid B) h
  unfold sigDigits at he
  rw [map_eq_iff_pointwise] at he
  ext i
  have hi := he i (by simp)
  by_cases ha : i∈A <;> by_cases hb : i∈B <;> simp_all

theorem ternary_code_bound (l : List Int) (h : ∀ a∈l, 0≤a ∧ a<3) :
    ternaryCode l < 3^l.length := by
  induction l with
  | nil => decide
  | cons a as ih =>
    have hhead := h a (by simp)
    have htail := ih (fun x hx => h x (by simp [hx]))
    have hnat : a.toNat<3 := by omega
    simp only [ternaryCode,List.length_cons,pow_succ]
    omega

theorem sig_code_bound (S : Sig) : sigCode S<1594323 := by
  have hb := ternary_code_bound (sigDigits S) (sig_digits_valid S)
  rw [sig_digits_length] at hb
  exact hb

def tupleCode (x : Prefix×Sig) : Nat :=
  sigCode x.1.1.1+1594323*(sigCode x.1.1.2+1594323*(sigCode x.1.2+1594323*sigCode x.2))

theorem tuple_code_inj : Function.Injective tupleCode := by
  rintro ⟨⟨⟨A,B⟩,C⟩,D⟩ ⟨⟨⟨E,F⟩,G⟩,H⟩ h
  simp only [tupleCode,Prod.fst,Prod.snd] at h
  have hA := sig_code_bound A; have hB := sig_code_bound B
  have hC := sig_code_bound C; have hD := sig_code_bound D
  have hE := sig_code_bound E; have hF := sig_code_bound F
  have hG := sig_code_bound G; have hH := sig_code_bound H
  have eq1 : sigCode A=sigCode E := by omega
  have eq2 : sigCode B=sigCode F := by omega
  have eq3 : sigCode C=sigCode G := by omega
  have eq4 : sigCode D=sigCode H := by omega
  rw [sig_code_inj eq1,sig_code_inj eq2,sig_code_inj eq3,sig_code_inj eq4]

#print axioms sig_code_inj
#print axioms tuple_code_inj
end DotLean001
