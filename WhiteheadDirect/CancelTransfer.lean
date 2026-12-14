import WhiteheadDirect.CancelRim

/-!
# Projection after cancellation

Slide the two systems of attaching maps together. The projection commutes
on the entire characteristic disk of each copy and on the unchanged graph.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m} {T : Turn m} (D : ∀ j, P.Track T j)

theorem srcH_zero (i : RelCWComplex.cell m.src.carrier 2) (s : I) :
    (srcH D i (0,s)).val = m.faceAt i (Rose.square s 0) := by
  obtain ⟨⟨j,k⟩,rfl⟩ := P.face.surjective i
  exact (srcH_val D j k 0 s).trans ((D j).initial k s)

theorem tgtH_zero (j : Fin m.faces) (s : I) :
    (tgtH D j (0,s)).val = P.tgt.disks.chart j (Rose.square s 0) := by
  let k : Fin (m.X.k j) := ⟨0,m.pos j⟩
  rw [tgtH_val D j k,(D j).initial,P.maps]

theorem srcH_natural (i : RelCWComplex.cell m.src.carrier 2) (t s : I) :
    P.graphMap (srcH D i (t,s)) = tgtH D (P.face.symm i).1 (t,s) := by
  apply Subtype.ext
  exact (tgtH_val D (P.face.symm i).1 (P.face.symm i).2 t s).symm

variable (A : Reattachment m.src (srcRim D)) (B : P.tgt.NewTarget (tgtRim D))

def srcSlide : AttachEquiv A.disks (actualAttachment (X := m.src.carrier) 2 m.src.dim) :=
  AttachEquiv.ofRimSlide _ _ A.base.symm (srcH D) (srcClosed D)
    (fun i s => (srcH_zero D i s).symm)
    (by
      intro i s r h
      obtain ⟨j,rfl⟩ := P.face.surjective i
      exact (P.sides j s r h).trans (srcH_zero D (P.face j) 0).symm)
    A.attach

def tgtSlide : AttachEquiv B.disks P.tgt.disks :=
  AttachEquiv.ofRimSlide _ _ B.base.symm (tgtH D) (tgtClosed D)
    (fun j s => (tgtH_zero D j s).symm)
    (by
      intro j s r h
      rw [tgtH_zero]
      exact (P.tgt.marking.sides j s r h).trans (P.tgt.marking.sides j 0 0 (.inl rfl)).symm)
    B.attach

/-- Cancel the adjacent pair on every lift and on the target at once. The
new source is connected, and the projection square commutes strictly. -/
theorem transfer :
    ∃ (e : ContinuousMap.HomotopyEquiv A.stage.carrier m.src.carrier)
      (r : C(B.stage.carrier,m.tgt.carrier)) (g : C(A.stage.carrier,B.stage.carrier)),
      ConnectedSpace A.stage.carrier ∧
      (∀ x : EdgeMap.graph m.src.carrier, g (A.base x).val = (B.base (P.graphMap x)).val) ∧
      (∀ i z, g (A.disks.chart i z) = B.disks.chart (P.face.symm i).1 z) ∧
      m.f.comp e.toFun = r.comp g := by
  let E := srcSlide D A
  let W := tgtSlide D B
  have disk (i : RelCWComplex.cell m.src.carrier 2) (z : Disk 2) :
      m.f (m.faceAt i z) = P.tgt.disks.chart (P.face.symm i).1 z := by
    obtain ⟨j,rfl⟩ := P.face.surjective i
    rw [P.maps,P.face.symm_apply_apply]
  have side (i : RelCWComplex.cell m.src.carrier 2) (t : I) (z : Period.S) :
      P.graphMap (E.slide i (t,z)) = W.slide (P.face.symm i).1 (t,z) :=
    rimSlide_natural (srcH D i) (tgtH D (P.face.symm i).1)
      (srcClosed D i) (tgtClosed D (P.face.symm i).1) P.graphMap (srcH_natural D i) t z
  obtain ⟨g,low,hd,hq⟩ := E.reattachMap W m.f P.graphMap (fun i => (P.face.symm i).1)
    (fun _ => rfl) disk side
  refine ⟨E.equiv,W.map,g,E.connected m.sc,?_,hd,hq⟩
  intro x
  have h := low (A.base x)
  change g (A.base x).val = (B.base (P.graphMap (A.base.symm (A.base x)))).val at h
  rwa [A.base.symm_apply_apply] at h

end WhiteheadDirect.Model.Polygon
