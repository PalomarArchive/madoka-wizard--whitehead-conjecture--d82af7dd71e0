import WhiteheadDirect.CancelPolygon
import WhiteheadDirect.CancelTransfer

/-!
# Cancellation of a pair of adjacent inverse letters

All copies of the backtrack are removed by compatible homotopies on
the actual attaching circles. This includes a backtrack across the
basepoint of a word. The graph and the number of copies of each face
are preserved, and the projection square commutes on the nose.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)

include P in
theorem cancelTurn (T : Turn m) :
    ∃ (n : Model.{u}) (e : ContinuousMap.HomotopyEquiv n.src.carrier m.src.carrier)
      (r : C(n.tgt.carrier,m.tgt.carrier)), n.Marked ∧
      Nonempty (CancelCounts m n {T.p,m.W.next T.p}) ∧ m.f.comp e.toFun = r.comp n.f := by
  let D := fun j => Classical.choice (P.track T j)
  obtain ⟨A⟩ := reattach m.src m.sf (srcRim D)
  obtain ⟨B⟩ := P.tgt.newTarget (tgtRim D)
  obtain ⟨e,r,g,sc,low,disk,comm⟩ := transfer D A B
  obtain ⟨C⟩ := P.cancelIndex T
  haveI : Finite (RelCWComplex.cell m.src.carrier 0) := m.sf.finite_cell 0
  let v : Fin m.vertices ≃ RelCWComplex.cell A.stage.carrier 0 :=
    (finCongr m.vc.symm).trans ((Finite.equivFin _).symm.trans A.vertices)
  let M : CancelMap A B := ⟨g,sc,low,disk,v⟩
  exact ⟨M.model C,e,r,M.marked C,⟨M.counts C⟩,comm⟩

include P in
theorem cancel (p : Fin m.positions)
    (inv : m.W.start (m.W.next p) = m.X.opp (m.W.start p))
    (lift : ∀ t, t < m.X.k (m.X.owner p) →
      m.disks.endAt (m.W.next p) t = reverseEnd (m.disks.endAt p t)) :
    ∃ n : Model.{u}, Marked n ∧ Nonempty (CancelCounts m n {p,m.W.next p}) ∧ Projects m n := by
  obtain ⟨n,e,r,mk,counts,eq⟩ := P.cancelTurn ⟨p,inv,lift⟩
  exact ⟨n,mk,counts,e,r,by rw [eq]⟩

end WhiteheadDirect.Model.Polygon
