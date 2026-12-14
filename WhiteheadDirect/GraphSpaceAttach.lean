import WhiteheadDirect.GraphSpace
import WhiteheadDirect.GraphSpaceCW
import WhiteheadDirect.GraphSpaceDisks

/-!
# Adjoining arbitrary attaching circles to a finite graph

The stages are realized by the finite CW structure on the quotient.
Vertex and edge charts agree with the given graph, pointwise and
including both ends of each oriented edge.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover (diskCenter)
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.GraphSpace
universe u

attribute [local instance] Stage.internal

variable {V E J : Type} {v : E × Bool → V} (G : GraphSpace.{u} V E v)
  [Finite V] [Finite E] [Finite J]

theorem attachDisks (r : J → C(Period.S,G.space)) : Nonempty (G.Attached r) := by
  let e := Homeomorph.refl (G.filled r).space
  let m : Charts.Atlas G (Filled.disks G r e) := ⟨Filled.base G r e⟩
  let h := Charts.homeo m
  refine ⟨{
    stage := Charts.stage m
    finite := Charts.finiteStage m
    disks := Filled.disks G r h
    base := Filled.base G r h
    vertices := Charts.vertices
    edges := Charts.edges
    faces := Charts.faces
    attach := Filled.attach G r h
    point := fun i => Charts.map_stage m 0 (.point i) (diskCenter 0)
    path := ?_
    chart := fun j z => Charts.map_stage m 2 (.face j) z }⟩
  intro i t
  let z := TwoSphere.pack (fun _ : Fin 1 => t)
  have ht : Rose.Charts.time z = t := congrFun
    (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0
  refine (Charts.map_stage m 1 (.edge i) z).trans ?_
  exact congrArg (fun s => (Filled.base G r h (G.path i s)).val) ht

end WhiteheadDirect.GraphSpace
