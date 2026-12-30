import DotLean001.TupleEncoding
import DotLean001.PrefixNormalization
open Finset
namespace DotLean001

def pairCode (p : PairSig) : Nat := sigCode p.1+1594323*sigCode p.2
theorem pair_code_inj : Function.Injective pairCode := by
  rintro ⟨A,B⟩ ⟨C,D⟩ h
  simp only [pairCode,Prod.fst,Prod.snd] at h
  have ha := sig_code_bound A
  have hc := sig_code_bound C
  have h1 : sigCode A=sigCode C := by omega
  have h2 : sigCode B=sigCode D := by omega
  rw [sig_code_inj h1,sig_code_inj h2]

theorem nodup_of_mapped {α β : Type*} (l : List α) (f : α→β) (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at h ⊢
    exact ⟨fun hx => h.1 (List.mem_map.mpr ⟨x,hx,rfl⟩),ih h.2⟩

theorem target_pairs_card (rs : List PrefixWitness)
    (h : ((rs.map Prod.fst).map pairCode).Nodup) :
    (targetPairs rs).card=rs.length := by
  unfold targetPairs
  rw [List.toFinset_card_of_nodup (nodup_of_mapped _ _ h),List.length_map]
#print axioms target_pairs_card
end DotLean001
