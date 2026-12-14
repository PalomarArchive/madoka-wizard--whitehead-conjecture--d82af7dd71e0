module

public import WhiteheadDirect.GraphSpace
public import WhiteheadDirect.CollapseCharts
public import WhiteheadDirect.ConseqCells
public import WhiteheadDirect.PeriodArcs
public import WhiteheadDirect.EdgeMap

/-!
# Attaching disks to a parametrized graph

The vertex, edge and disk charts must agree with the given data.
-/

@[expose] public section

open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

namespace GraphSpace

attribute [local instance] Stage.internal

variable {V E : Type} {v : E × Bool → V}

structure Attached (G : GraphSpace.{u} V E v) {J : Type} (r : J → C(Period.S,G.space)) where
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  disks : Attachment stage.carrier J 2
  base : G.space ≃ₜ disks.lower
  vertices : V ≃ RelCWComplex.cell stage.carrier 0
  edges : E ≃ RelCWComplex.cell stage.carrier 1
  faces : J ≃ RelCWComplex.cell stage.carrier 2
  attach : ∀ j z, Cells.attach disks j z = base (r j z)
  point : ∀ i, (EdgeMap.point (vertices i)).val = (base (G.point i)).val
  path : ∀ e t, (EdgeMap.path (edges e) t).val = (base (G.path e t)).val
  chart : ∀ j z, Model.Polygon.chart stage (faces j) z = disks.chart j z

end GraphSpace
end WhiteheadDirect
