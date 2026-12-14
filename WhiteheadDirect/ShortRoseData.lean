module

public import WhiteheadDirect.ShortWalk

/-!
# Target of a supported collapse, before reading its words

The attachment and paths here have their actual prescribed
parametrizations, including the endpoints of every oriented edge.
-/
@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Shortened
universe u

variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} (S : P.Shortened F L h)
    {J B : Type} (face : J ≃ {j : Fin m.faces // j ∉ F})
    (letter : B ≃ {a : Fin m.letters // a ∉ L})

structure RoseData where
  disks : Attachment S.tgt.carrier J 2
  pt : disks.lower
  b : Rose.Bouquet B pt
  loop : J → Path pt pt
  bottom : ∀ j t, disks.chart j (Rose.square t 0) = (loop j t).val
  sides : ∀ j s t, s = 0 ∨ s = 1 ∨ t = 1 → disks.chart j (Rose.square s t) = pt.val
  charts : ∀ j z, disks.chart j z = chart S.tgt (P.newFaces F L h (face j)) z
  edges : ∀ a t, (b.edge a t).val =
    S.targetHomeo (P.targetProj F L h (P.tgt.marking.b.edge (letter a).val t).val)

end WhiteheadDirect.Model.Polygon.Shortened
