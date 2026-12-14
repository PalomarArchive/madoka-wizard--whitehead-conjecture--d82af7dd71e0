import WhiteheadDirect.CancelBase
import WhiteheadDirect.CancelModel
import WhiteheadDirect.IntervalTarget
import WhiteheadDirect.BoundaryIncidence

/-!
# Polygonal marking on a cancelled model

Renumbering the surviving occurrences leaves the lifted intervals and
the signs in the free group unchanged. Boundary incidence follows from
the intervals of the new charts.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m} {T : Turn m} {D : ∀ j, P.Track T j}
    {A : Reattachment m.src (srcRim D)} {B : P.tgt.NewTarget (tgtRim D)}

namespace CancelMap
variable (M : CancelMap A B) (C : P.CancelIndex T)

theorem maps (j : Σ j : Fin m.faces, Fin (m.X.k j)) (z : Disk 2) :
    M.g (chart A.stage (face (A := A) j) z) = B.disks.chart j.1 z := by
  rw [face,Equiv.trans_apply,A.chart,M.disk,P.face.symm_apply_apply]

def label (B : P.tgt.NewTarget (tgtRim D)) (i : Fin m.dirs) : C(I,B.stage.carrier) :=
  if (m.X.direction i).2 then (incl B.disks.lower).comp (B.b.edge (m.X.letter i)).toContinuousMap
  else (incl B.disks.lower).comp (B.b.edge (m.X.letter i)).symm.toContinuousMap

theorem signs (B : P.tgt.NewTarget (tgtRim D)) (i : Fin m.dirs) (t : I) :
    label B i t = (B.b.edge (m.X.letter i)
      (if (m.X.direction i).2 then t else unitInterval.symm t)).val := by
  unfold label
  split <;> rfl

theorem reads (a : m.End) (t : I) : M.g (M.graph.walk a t) = label B (m.X.label a) t := by
  rw [M.walk,M.low,signs,B.edge]
  apply congrArg (fun x => (B.base x).val)
  apply Subtype.ext
  rw [P.graphMap_val,walk_old,P.src.reads,P.signed]

theorem ambient : Ambient.{u} (fun j => readWord (M.model C).X
    ((C.lists.word j).map (M.model C).W.start)) := by
  have eq (j : Fin m.faces) :
      readWord (M.model C).X ((C.lists.word j).map (M.model C).W.start) =
        readWord m.X (((P.tgt.positions j).filter (m.erasePair T.p)).map m.W.start) := by
    rw [← C.lists.map j,List.map_map]
    rfl
  exact (funext eq).symm ▸ P.cancel_ambient T.p T.inv

theorem marked : (M.model C).Marked := by
  obtain ⟨loop,bottom,side,interval⟩ := cancel_base D B
  have atPos (j : Fin m.faces) (q : Fin C.r) (u v : List (Fin C.r))
      (w : C.lists.word j = u ++ q :: v) (t s : I)
      (time : (s : ℝ) * ((C.lists.word j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
      loop j s = B.b.edge (m.X.letter (m.W.start (C.pos q).val))
        (if (m.X.direction (m.W.start (C.pos q).val)).2 then t else unitInterval.symm t) := by
    let pos := fun q => (C.pos q).val
    apply interval j _ (u.map pos) (v.map pos) _ t s
    · simpa only [← C.lists.map j,List.length_map] using time
    · rw [← C.lists.map j,w,List.map_append,List.map_cons]
  let R := intervalTarget (M.model C) C.lists.word C.lists.nodup C.lists.cycle.mem B.disks
    (B.base P.tgt.marking.pt) B.b loop bottom side atPos (M.ambient C)
  let S : SourceData (M.model C) := {
    edge := M.graph.edge
    vertex := M.graph.point
    label := label B
    starts := M.graph.starts
    reads := M.reads
    incidence := boundary_incidence R M.graph.edge (face (A := A)) (M.table C).follows (sides A) }
  exact ⟨⟨S,R,face (A := A),signs B,M.maps,C.lists.cycle.order,(M.table C).follows,sides A⟩⟩

end CancelMap
end WhiteheadDirect.Model.Polygon
