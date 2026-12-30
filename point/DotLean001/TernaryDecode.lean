import DotLean001.TernaryEncoding
namespace DotLean001
def decodeTernary : Nat → Nat → List Int
  | 0,_ => []
  | n+1,k => Int.ofNat (k%3) :: decodeTernary n (k/3)

theorem decode_code (l : List Int) (hl : ∀ a∈l, 0≤a ∧ a<3) :
    decodeTernary l.length (ternaryCode l)=l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := hl a (by simp)
    have hnat : a.toNat < 3 := by omega
    have hdiv : (a.toNat+3*ternaryCode as)/3=ternaryCode as := by omega
    have hmod : (a.toNat+3*ternaryCode as)%3=a.toNat := by omega
    simp only [List.length_cons,ternaryCode,decodeTernary,hdiv,hmod]
    have hai : Int.ofNat a.toNat=a := by
      change (a.toNat : Int)=a
      exact Int.toNat_of_nonneg ha.1
    rw [hai,ih (fun b hb => hl b (by simp [hb]))]

#print axioms decode_code
end DotLean001
