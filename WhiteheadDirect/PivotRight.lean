import WhiteheadDirect.PivotFinal
import WhiteheadDirect.PivotScale
import WhiteheadDirect.PlanLoops
import WhiteheadDirect.PlanDrop

/-!
# Projection of the expanded source onto the new polygonal space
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

theorem rightSource (d : Scale (P.expandWords H) (m.newKeep i H)) :
    ∃ (q : C(S.A.stage.carrier,N.A.stage.carrier))
      (g : (m.pivotDrop i H matchEdges).Map S.G N.G), ForestCollapse q ∧
      (∀ j z, q (S.A.disks.chart j z) = N.A.disks.chart j (Pause.phi (d.time j.1) z)) ∧
      ∀ x, q (S.A.base x).val = (N.A.base (g.f x)).val := by
  obtain ⟨g⟩ := (m.pivotDrop i H matchEdges).map S.G N.G
  have retain (j : Fin m.faces) (k : Fin (m.X.k j)) (a : m.expandPos H) (u v : List (m.expandPos H))
      (word : P.expandWords H j = u ++ a :: v) (ha : m.newKeep i H a = true) (t s : I)
      (time : (s : ℝ) * (((P.expandWords H j).filter (m.newKeep i H)).length : ℝ) =
        ((v.filter (m.newKeep i H)).length : ℝ) + (t : ℝ)) :
      N.A.disks.chart ⟨j,k⟩ (Rose.square s 0) =
        (N.A.base (g.f ((P.expand H ess).walk S.G (m.expandEnds H a k.val) t))).val := by
    obtain ⟨p,x,y,rfl,w,h⟩ := keep_interval (m.includePos i H) (P.new_list i H ess j)
      a u v word ha t s time
    have own := (P.pivot_mem i H j p).mp (by simp [w])
    have eq := m.pivot_lift i H p k.val (by rw [own]; exact k.isLt)
    refine (N.bottom j k p x y w t s h).trans ?_
    change (N.A.base ((P.finalPlan i H ess hi ho matchEdges).walk N.G (m.pivotEnds i H p k.val) t)).val = _
    rw [← eq]
    obtain ⟨hx,he⟩ := m.pivotDrop_keep i H matchEdges (m.pivotEnds i H p k.val).1
    unfold Plan.walk
    rw [show ∀ z, g.f (S.G.path (m.includeE i (m.pivotEnds i H p k.val).1) z) =
      N.G.path (m.pivotEnds i H p k.val).1 z from fun z => by
        have hg := g.keep ⟨_,hx⟩ z
        rw [he] at hg
        exact hg]
  obtain ⟨q,hq,chart,forest⟩ := S.drop g N.A.disks N.A.base (Equiv.refl _) (m.newKeep i H)
    d.time d.ne d.mono d.zero d.one d.scale (m.pivot_erased i H) retain N.sides
  exact ⟨q,g,forest,chart,hq⟩

theorem final_vertex (v : m.pivotV i H) :
    N.f (N.A.base (N.G.point v)).val = N.B.pt.val := by
  obtain ⟨⟨a,b⟩,rfl⟩ := m.pivotPoint_onto i H v
  have eq := N.edge (.inr a,!b) 0
  rw [Plan.walk_zero] at eq
  have vert : (P.finalPlan i H ess hi ho matchEdges).vertex (.inr a,!b) =
      m.pivotPoint i H (a,b) := by cases b <;> rfl
  rw [vert] at eq
  refine eq.trans (congrArg Subtype.val ?_)
  split
  · exact (N.B.b.edge _).source
  · rw [unitInterval.symm_zero]
    exact (N.B.b.edge _).target

end WhiteheadDirect.Model.Polygon
