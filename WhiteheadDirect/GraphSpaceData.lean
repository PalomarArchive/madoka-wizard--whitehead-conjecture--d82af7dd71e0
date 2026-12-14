import WhiteheadDirect.ReattachData

/-!
# Finite oriented graphs with parametrized cells

The two signs of an edge give its initial and terminal vertices. The
geometric realization remembers the whole path on each edge. After
attaching disks, these paths and vertices must be the actual CW charts.
-/

open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

structure GraphSpace (V E : Type) (v : E × Bool → V) where
  space : Type u
  [top : TopologicalSpace space]
  [hausdorff : T2Space space]
  [compact : CompactSpace space]
  point : V → space
  path : E → C(I,space)
  zero : ∀ e, path e 0 = point (v (e,true))
  one : ∀ e, path e 1 = point (v (e,false))
  pinj : Function.Injective point
  away : ∀ e t i, path e t = point i → t = 0 ∨ t = 1
  disj : ∀ e f s t, s ≠ 0 → s ≠ 1 → path e s = path f t → e = f ∧ s = t
  cover : ∀ x, (∃ i, point i = x) ∨ ∃ e t, path e t = x

attribute [instance] GraphSpace.top GraphSpace.hausdorff GraphSpace.compact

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
