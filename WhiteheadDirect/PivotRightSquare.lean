import WhiteheadDirect.PivotRight
import WhiteheadDirect.PivotSquare
import WhiteheadDirect.PivotTargets

/-!
# The square on the new side of the common expansion

On each lifted disk both projections use the same time change. An
old edge labelled by the pivot is sent to a vertex, while a connector
is read in the chosen direction of that pivot.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs) (H : Finset (Fin m.dirs))
    (ess : m.Essential) (hi : i ∈ H) (ho : m.X.opp i ∉ H) (matchEdges : Matching m.X i H)
    (S : (P.expand H ess).Space.{u}) (N : (P.finalPlan i H ess hi ho matchEdges).Space.{u})

theorem projected_edge (f : (m.pivotDrop i H matchEdges).Map S.G N.G)
    (e : Fin m.edges ⊕ Fin m.vertices) (t : I) :
    N.f (N.A.base (f.f (S.G.path e t))).val =
      match e with
      | .inl a => if m.X.letter (m.X.label (a,true)) = m.X.letter i then N.B.pt.val else
          (N.B.b.edge (m.X.letter (m.X.label (a,true)))
            (if (m.X.direction (m.X.label (a,true))).2 then t else unitInterval.symm t)).val
      | .inr _ => (N.B.b.edge (m.X.letter i)
          (if (m.X.direction i).2 then t else unitInterval.symm t)).val := by
  have kept (a : m.pivotE i) :
      f.f (S.G.path (m.includeE i a) t) = N.G.path a t := by
    obtain ⟨h,he⟩ := m.pivotDrop_keep i H matchEdges a
    exact (f.keep ⟨_,h⟩ t).trans (congrArg (fun x => N.G.path x t) he)
  cases e with
  | inl a =>
    by_cases h : m.X.letter (m.X.label (a,true)) = m.X.letter i
    · simp only [if_pos h]
      have he := f.erase ⟨.inl a,h⟩ t
      exact (congrArg (fun x => N.f (N.A.base x).val) he).trans
        (P.final_vertex i H ess hi ho matchEdges N _)
    · simp only [if_neg h]
      let b : m.pivotE i := .inl ⟨a,h⟩
      exact (congrArg (fun x => N.f (N.A.base x).val) (kept b)).trans (N.edge (b,true) t)
  | inr v =>
    exact (congrArg (fun x => N.f (N.A.base x).val) (kept (.inr v))).trans
      (N.edge (.inr v,true) t)

variable
    (T : (P.expandTarget H ess).Space.{u}) (g : C(S.A.stage.carrier,T.A.stage.carrier))
    (ge : ∀ a t, g (S.A.base ((P.expand H ess).walk S.G a t)).val =
      (T.A.base ((P.expandTarget H ess).walk T.G (m.expandLabel a) t)).val)
    (gd : ∀ j z, g (S.A.disks.chart j z) = T.A.disks.chart j.1 z)

include ge gd in
theorem rightSquare (d : Scale (P.expandWords H) (m.newKeep i H)) :
    ∃ (q : C(S.A.stage.carrier,N.A.stage.carrier)) (r : C(T.A.stage.carrier,N.B.stage.carrier)),
      ForestCollapse q ∧ ForestCollapse r ∧ N.f.comp q = r.comp g := by
  obtain ⟨q,f,hq,dq,eq⟩ := P.rightSource i H ess hi ho matchEdges S N d
  obtain ⟨r,hr,dr,er⟩ := P.rightTarget i H ess hi ho matchEdges T N d
  refine ⟨q,r,hq,hr,P.square H ess S T g ge gd _ _ ?_ ?_⟩
  · intro a t
    rw [ContinuousMap.comp_apply,eq,P.projected_edge i H ess hi ho matchEdges S N f]
    cases a with
    | inl a => exact (er (.inl (m.X.letter (m.X.label (a,true))))
        (if (m.X.direction (m.X.label (a,true))).2 then t else unitInterval.symm t)).symm
    | inr v => exact (er (.inr ()) t).symm
  · intro j z
    rw [ContinuousMap.comp_apply,dq,dr]
    exact N.disk j _

end WhiteheadDirect.Model.Polygon
