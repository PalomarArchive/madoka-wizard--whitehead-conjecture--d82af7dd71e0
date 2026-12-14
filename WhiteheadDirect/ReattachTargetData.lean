import WhiteheadDirect.ReattachData

/-!
# Reattaching the target disks on the marked bouquet

The new bouquet retains the old oriented loops. The counts concern
the actual CW cells of the new stage.
-/

open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.TargetData
universe u

variable {m : Model.{u}}

structure NewTarget (T : TargetData m) (r : Fin m.faces → C(Period.S,T.disks.lower)) where
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  tv : Nat.card (RelCWComplex.cell stage.carrier 0) = 1
  te : Nat.card (RelCWComplex.cell stage.carrier 1) = m.letters
  tj : Nat.card (RelCWComplex.cell stage.carrier 2) = m.faces
  disks : Attachment stage.carrier (Fin m.faces) 2
  base : T.disks.lower ≃ₜ disks.lower
  attach : ∀ j z, Cells.attach disks j z = base (r j z)
  b : Rose.Bouquet (Fin m.letters) (base T.marking.pt)
  edge : ∀ i t, b.edge i t = base (T.marking.b.edge i t)

end WhiteheadDirect.Model.TargetData
