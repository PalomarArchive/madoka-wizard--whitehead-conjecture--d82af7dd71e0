module

public import WhiteheadDirect.RoseCW

/-!
# A marked rose with prescribed intervals on every attaching loop
-/

@[expose] public section

open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

def Plan.letter {L : Type} (a : L × Bool) : FreeGroup L :=
  if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹

structure WordRose (J L : Type) (w : J → List (L × Bool)) where
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  disks : Attachment stage.carrier J 2
  pt : disks.lower
  b : Rose.Bouquet L pt
  loop : J → Path pt pt
  bottom : ∀ j s, disks.chart j (Rose.square s 0) = (loop j s).val
  sides : ∀ j s r, s = 0 ∨ s = 1 ∨ r = 1 → disks.chart j (Rose.square s r) = pt.val
  interval : ∀ j a u v, w j = u ++ a :: v → ∀ t s : I,
    (s : ℝ) * ((w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    loop j s = b.edge a.1 (if a.2 then t else unitInterval.symm t)

end WhiteheadDirect
