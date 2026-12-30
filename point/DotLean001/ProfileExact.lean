import DotLean001.ProfileSound
namespace DotLean001

theorem partitions_mem_sound (fuel cap rem : Nat) (p : List Nat)
    (hm : p ∈ partitions fuel cap rem) :
    p.sum=rem ∧ p.Pairwise (fun x y => y≤x) ∧ ∀ x∈p, 0<x ∧ x≤cap := by
  induction fuel generalizing cap rem p with
  | zero =>
    by_cases hr : rem=0
    · subst rem
      simp [partitions] at hm
      subst p
      simp
    · simp [partitions,hr] at hm
  | succ fuel ih =>
    by_cases hr : rem=0
    · subst rem
      simp [partitions] at hm
      subst p
      simp
    · simp only [partitions,hr,if_false,List.mem_flatMap] at hm
      obtain ⟨g,hg,hp⟩ := hm
      have hglt := List.mem_range.mp hg
      by_cases hg0 : g=0
      · simp [hg0] at hp
      · simp only [hg0,if_false,List.mem_map] at hp
        obtain ⟨gs,hgs,rfl⟩ := hp
        obtain ⟨hs,hord,hall⟩ := ih g (rem-g) gs hgs
        refine ⟨?_,List.pairwise_cons.mpr ⟨fun y hy => (hall y hy).2,hord⟩,?_⟩
        · simp only [List.sum_cons]; omega
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · omega
          · have hgcap : g≤cap := by omega
            exact ⟨(hall y hy).1,le_trans (hall y hy).2 hgcap⟩

theorem profile_iff (p : List Nat) :
    p∈admissibleProfiles ↔ p.sum=22 ∧
      p.Pairwise (fun x y => y≤x) ∧ (∀ x∈p, 0<x ∧ x≤9) ∧
      146≤(p.map (fun g => g*g)).sum := by
  constructor
  · intro h
    have hm : p∈partitions 22 9 22 := by
      exact List.mem_filter.mp h |>.1
    have hsq : 146≤(p.map (fun g => g*g)).sum := by
      have h0 := (List.mem_filter.mp h).2
      simpa using h0
    obtain ⟨hs,ho,hp⟩ := partitions_mem_sound 22 9 22 p hm
    exact ⟨hs,ho,hp,hsq⟩
  · rintro ⟨hs,ho,hp,hsq⟩
    exact admissible_profile_included p hs (fun x hx => (hp x hx).1) (fun x hx => (hp x hx).2) ho hsq
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem admissibleProfiles_nodup : admissibleProfiles.Nodup := by decide
#print axioms profile_iff
#print axioms admissibleProfiles_nodup
end DotLean001
