import WhiteheadDirect.RoseCW

/-!
# A marked rose with prescribed intervals on every attaching loop
-/

open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

structure WordRose (J L : Type) (w : J → List (L × Bool)) where
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  tv : Nat.card (RelCWComplex.cell stage.carrier 0) = 1
  te : Nat.card (RelCWComplex.cell stage.carrier 1) = Nat.card L
  tj : Nat.card (RelCWComplex.cell stage.carrier 2) = Nat.card J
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
