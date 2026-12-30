import DotLean001.ProfileComplete
namespace DotLean001

theorem profile_length_le_sum (p : List Nat) (hpos : ∀ x ∈ p, 0 < x) :
    p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons g gs ih =>
    have hp := hpos g (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem admissible_profile_included (p : List Nat)
    (hsum : p.sum=22) (hpos : ∀ g∈p, 0<g) (hcap : ∀ g∈p, g≤9)
    (horder : p.Pairwise (fun x y => y≤x))
    (hsq : 146≤(p.map (fun g => g*g)).sum) :
    p ∈ admissibleProfiles := by
  have hlen := profile_length_le_sum p hpos
  exact profile_mem_complete p (by omega) hsum hpos hcap horder hsq

#print axioms admissible_profile_included
end DotLean001
