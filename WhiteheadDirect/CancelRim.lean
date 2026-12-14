import WhiteheadDirect.CancelTime
import WhiteheadDirect.ReattachTarget
import WhiteheadDirect.RimSlide
import WhiteheadDirect.ReattachMap

/-!
# Attaching circles after a cancellation

Use the track of each lifted disk in the source graph. The maps of these
tracks into the target agree pointwise on all copies of the same disk,
so any copy gives the required deformation of the corresponding word.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m} {T : Turn m} (D : ∀ j, P.Track T j)

def srcH (i : RelCWComplex.cell m.src.carrier 2) :
    C(I × I,EdgeMap.graph m.src.carrier) :=
  let j := P.face.symm i
  ⟨fun z => ⟨(D j.1).H j.2 z,(D j.1).graph j.2 z.1 z.2⟩,
    ((D j.1).H j.2).continuous.subtype_mk _⟩

theorem srcH_val (j : Fin m.faces) (k : Fin (m.X.k j)) (t s : I) :
    (srcH D (P.face ⟨j,k⟩) (t,s)).val = (D j).H k (t,s) := by
  exact congrArg (fun q : Σ j : Fin m.faces, Fin (m.X.k j) => (D q.1).H q.2 (t,s))
    (P.face.symm_apply_apply ⟨j,k⟩)

theorem srcClosed (i : RelCWComplex.cell m.src.carrier 2) (t : I) :
    srcH D i (t,1) = srcH D i (t,0) :=
  Subtype.ext ((D (P.face.symm i).1).closed (P.face.symm i).2 t)

/-- The choice of copy zero is immaterial by naturality of the tracks. -/
def tgtH (j : Fin m.faces) : C(I × I,P.tgt.disks.lower) :=
  P.graphMap.comp (srcH D (P.face ⟨j,⟨0,m.pos j⟩⟩))

theorem tgtH_val (j : Fin m.faces) (k : Fin (m.X.k j)) (t s : I) :
    (tgtH D j (t,s)).val = m.f ((D j).H k (t,s)) := by
  rw [tgtH,ContinuousMap.comp_apply,P.graphMap_val,srcH_val]
  exact (D j).natural _ k t s

theorem tgtClosed (j : Fin m.faces) (t : I) : tgtH D j (t,1) = tgtH D j (t,0) :=
  congrArg P.graphMap (srcClosed D (P.face ⟨j,⟨0,m.pos j⟩⟩) t)

abbrev srcRim := newRim (srcH D) (srcClosed D)
abbrev tgtRim := newRim (tgtH D) (tgtClosed D)

end WhiteheadDirect.Model.Polygon
