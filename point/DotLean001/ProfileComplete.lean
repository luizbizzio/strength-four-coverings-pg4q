import DotLean001.Profile
namespace DotLean001

theorem partitions_mem_complete (p : List Nat) (fuel cap rem : Nat)
    (hlen : p.length ≤ fuel) (hsum : p.sum = rem)
    (hpos : ∀ x ∈ p, 0 < x) (hcap : ∀ x ∈ p, x ≤ cap)
    (horder : p.Pairwise (fun x y => y ≤ x)) :
    p ∈ partitions fuel cap rem := by
  induction p generalizing fuel cap rem with
  | nil =>
    simp at hsum
    subst rem
    cases fuel <;> simp [partitions]
  | cons g gs ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hgpos := hpos g (by simp)
      have hgcap := hcap g (by simp)
      have hsum' : g + gs.sum = rem := by simpa using hsum
      have hrem : rem ≠ 0 := by omega
      have hgrem : g ≤ rem := by omega
      have htail := (List.pairwise_cons.mp horder)
      have hmem : gs ∈ partitions fuel g (rem-g) := ih fuel g (rem-g)
        (by simpa using hlen) (by omega) (fun y hy => hpos y (by simp [hy]))
        htail.1 htail.2
      simp only [partitions, hrem, if_false, List.mem_flatMap]
      refine ⟨g, List.mem_range.mpr (by omega), ?_⟩
      have hg0 : g ≠ 0 := by omega
      simp only [hg0, if_false, List.mem_map]
      exact ⟨gs, hmem, rfl⟩

theorem profile_mem_complete (p : List Nat) (hlen : p.length ≤ 22)
    (hsum : p.sum=22) (hpos : ∀ g∈p, 0<g) (hcap : ∀ g∈p, g≤9)
    (horder : p.Pairwise (fun x y => y≤x))
    (hsq : 146≤(p.map (fun g => g*g)).sum) :
    p ∈ admissibleProfiles := by
  have h := partitions_mem_complete p 22 9 22 hlen hsum hpos hcap horder
  simp [admissibleProfiles, h, hsq]

#print axioms partitions_mem_complete
#print axioms profile_mem_complete
end DotLean001
