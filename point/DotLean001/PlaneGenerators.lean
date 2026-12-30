import DotLean001.PlaneFacts
open Finset
namespace DotLean001
-- Nine proposed elementary projective automorphisms, verified against
-- the canonical finite plane. No claim about generating an entire group.
def genPerm : Fin 9 → Fin 13 → Fin 13 := ![
  ![0,7,8,9,4,5,6,10,12,11,1,3,2],
  ![5,1,8,11,4,6,0,7,12,3,10,9,2],
  ![0,1,2,3,7,8,9,10,11,12,4,5,6],
  ![2,1,3,0,4,8,12,7,11,6,10,5,9],
  ![0,1,2,3,5,6,4,8,9,7,11,12,10],
  ![0,2,3,1,4,5,6,8,9,7,12,10,11],
  ![0,4,5,6,1,2,3,7,8,9,10,12,11],
  ![1,0,2,3,4,7,10,5,8,11,6,9,12],
  ![0,1,2,3,4,6,5,10,12,11,7,9,8]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem genPerm_inj : ∀ g : Fin 9, ∀ i j : Fin 13, genPerm g i=genPerm g j → i=j := by decide
def genEmbed (g : Fin 9) : Fin 13 ↪ Fin 13 :=
  ⟨genPerm g,fun i j h => genPerm_inj g i j h⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem generators_preserve_plane : ∀ g : Fin 9,
    planeSet.image (fun L => L.map (genEmbed g))=planeSet := by decide
noncomputable def genEquiv (g : Fin 9) : Fin 13 ≃ Fin 13 :=
  Equiv.ofBijective (genPerm g) ⟨fun i j h => genPerm_inj g i j h,
    Finite.surjective_of_injective (fun i j h => genPerm_inj g i j h)⟩
#print axioms genPerm_inj
#print axioms generators_preserve_plane
end DotLean001
