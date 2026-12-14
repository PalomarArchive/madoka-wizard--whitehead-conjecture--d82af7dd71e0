import WhiteheadDirect.PivotTarget

/-!
# Checking a projection square on the expanded complex

The endpoints of a connecting edge include both vertices over its
original vertex. Thus agreement on the closed edges and characteristic
disks suffices everywhere, with no separate vertex condition.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (H : Finset (Fin m.dirs)) (ess : m.Essential)
  (S : (P.expand H ess).Space.{u}) (T : (P.expandTarget H ess).Space.{u})
  (g : C(S.A.stage.carrier,T.A.stage.carrier))
  (ge : ∀ a t, g (S.A.base ((P.expand H ess).walk S.G a t)).val =
    (T.A.base ((P.expandTarget H ess).walk T.G (m.expandLabel a) t)).val)
  (gd : ∀ j z, g (S.A.disks.chart j z) = T.A.disks.chart j.1 z)

include ge gd in
theorem square {Y : Type u} [TopologicalSpace Y]
    (p : C(S.A.stage.carrier,Y)) (r : C(T.A.stage.carrier,Y))
    (edge : ∀ e t, p (S.A.base (S.G.path e t)).val =
      r (T.A.base ((P.expandTarget H ess).walk T.G (m.expandLabel (e,true)) t)).val)
    (disk : ∀ j z, p (S.A.disks.chart j z) = r (T.A.disks.chart j.1 z)) :
    p = r.comp g := by
  have edges (e) (t : I) : p (S.A.base (S.G.path e t)).val =
      r (g (S.A.base (S.G.path e t)).val) :=
    (edge e t).trans (congrArg r (ge (e,true) t)).symm
  apply ContinuousMap.ext
  intro x
  obtain ⟨y|⟨j,z⟩,rfl⟩ := S.A.disks.quotient.surjective x
  · obtain ⟨w,rfl⟩ := S.A.base.surjective y
    have hw : ∃ e t, S.G.path e t = w := by
      rcases S.G.cover w with ⟨⟨v,_|_⟩,hv⟩|he
      · exact ⟨.inr v,0,(S.G.zero (.inr v)).trans hv⟩
      · exact ⟨.inr v,1,(S.G.one (.inr v)).trans hv⟩
      · exact he
    obtain ⟨e,t,rfl⟩ := hw
    exact edges e t
  · exact (disk j z).trans (congrArg r (gd j z)).symm

end WhiteheadDirect.Model.Polygon
