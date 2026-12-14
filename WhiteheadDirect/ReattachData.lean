import WhiteheadDirect.CollapseCharts
import WhiteheadDirect.ConseqCells
import WhiteheadDirect.PeriodArcs
import WhiteheadDirect.EdgeMap

/-!
# Replacing the attaching maps on a fixed graph

A reattachment keeps the vertices, oriented edges and two-cell indices.
The graph homeomorphism identifies the new attaching maps with the
prescribed circle maps, pointwise on the entire parameter sphere.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

structure Reattachment (A : Stage.{u})
    (r : RelCWComplex.cell A.carrier 2 → C(Period.S,EdgeMap.graph A.carrier)) where
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  disks : Attachment stage.carrier (RelCWComplex.cell A.carrier 2) 2
  base : EdgeMap.graph A.carrier ≃ₜ disks.lower
  vertices : RelCWComplex.cell A.carrier 0 ≃ RelCWComplex.cell stage.carrier 0
  edges : RelCWComplex.cell A.carrier 1 ≃ RelCWComplex.cell stage.carrier 1
  faces : RelCWComplex.cell A.carrier 2 ≃ RelCWComplex.cell stage.carrier 2
  attach : ∀ j z, Cells.attach disks j z = base (r j z)
  point : ∀ i, (EdgeMap.point (vertices i)).val = (base (EdgeMap.point i)).val
  path : ∀ e t, (EdgeMap.path (edges e) t).val = (base (EdgeMap.path e t)).val
  chart : ∀ j z, Model.Polygon.chart stage (faces j) z = disks.chart j z

end WhiteheadDirect
