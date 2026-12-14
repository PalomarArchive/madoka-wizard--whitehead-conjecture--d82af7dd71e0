import WhiteheadDirect.PivotSquare
import WhiteheadDirect.PivotLeft
import WhiteheadDirect.PivotTargets

/-!
# The square for the projection onto the original map

Both horizontal projections use the same change of time on every
expanded disk. The connecting edges are sent to original vertices
upstairs and to the bouquet point downstairs.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (H : Finset (Fin m.dirs)) (ess : m.Essential)
  (S : (P.expand H ess).Space.{u}) (T : (P.expandTarget H ess).Space.{u})
  (g : C(S.A.stage.carrier,T.A.stage.carrier))
  (ge : ∀ a t, g (S.A.base ((P.expand H ess).walk S.G a t)).val =
    (T.A.base ((P.expandTarget H ess).walk T.G (m.expandLabel a) t)).val)
  (gd : ∀ j z, g (S.A.disks.chart j z) = T.A.disks.chart j.1 z)

include ess in
theorem vertex_image (v : Fin m.vertices) : m.f (P.src.vertex v) = P.tgt.marking.pt.val := by
  obtain ⟨a,rfl⟩ := m.incident ess v
  rw [← P.src.starts,P.src.reads,P.signed]
  cases (m.X.direction (m.X.label a)).2 <;> simp

include ge gd in
theorem leftSquare (d : Scale (P.expandWords H) (m.oldKeep H)) :
    ∃ (p : C(S.A.stage.carrier,m.src.carrier)) (r : C(T.A.stage.carrier,m.tgt.carrier)),
      ForestCollapse p ∧ m.f.comp p = r.comp g := by
  obtain ⟨p,hp,pd,pe,pv⟩ := P.leftSource H ess S d
  obtain ⟨r,_,rd,re⟩ := P.leftTarget H ess T d
  refine ⟨p,r,hp,P.square H ess S T g ge gd (m.f.comp p) r ?_ ?_⟩
  · rintro (e|v) t
    · have h : p (S.A.base (S.G.path (.inl e) t)).val = m.walk P.src.edge (e,true) t :=
        pe (e,true) t
      rw [ContinuousMap.comp_apply,h,P.src.reads,P.signed]
      exact (re (.inl (m.X.letter (m.X.label (e,true))))
        (if (m.X.direction (m.X.label (e,true))).2 then t else σ t)).symm
    · rw [ContinuousMap.comp_apply,pv,P.vertex_image ess]
      exact (re (.inr ()) t).symm
  · intro j z
    rw [ContinuousMap.comp_apply,pd,P.maps,rd]

end WhiteheadDirect.Model.Polygon
