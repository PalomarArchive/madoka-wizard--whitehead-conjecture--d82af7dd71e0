import WhiteheadDirect.PivotRose
import WhiteheadDirect.PivotTarget
import WhiteheadDirect.PivotFinal

/-!
# Retained intervals on the two target projections

For the old target, compute the original attaching interval from any
source copy. For the new one, the joining edge takes the pivot letter's
place and may have to be traversed with the inverse parameter.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs) (H : Finset (Fin m.dirs))
    (ess : m.Essential) (hi : i ∈ H) (ho : m.X.opp i ∉ H) (mat : Matching m.X i H)
    (T : (P.expandTarget H ess).Space.{u}) (N : (P.finalPlan i H ess hi ho mat).Space.{u})

theorem leftRetained (f : C(T.G.space,P.tgt.disks.lower))
    (edge : ∀ l t, f (T.G.path (.inl l) t) = P.tgt.marking.b.edge l t)
    (j : Fin m.faces) (p : Fin m.positions) (u v : List (Fin m.positions))
    (word : P.tgt.positions j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    P.tgt.disks.chart j (Rose.square s 0) =
      (f ((P.expandTarget H ess).walk T.G (m.expandStart H (.inl p)) t)).val := by
  let k : Fin (m.X.k j) := ⟨0,m.pos j⟩
  have lab : m.X.label (m.disks.endAt p k.val) = m.W.start p := m.disks.labels p 0 (m.pos _)
  refine (P.maps ⟨j,k⟩ (Rose.square s 0)).symm.trans ?_
  rw [P.bottom j k p u v word t s time,P.src.reads,lab,P.signed]
  simp only [Plan.walk,expandStart,edge]
  rfl

theorem rightRetained (f : C(T.G.space,N.B.disks.lower))
    (old : ∀ l, l ≠ m.X.letter i → ∀ t, f (T.G.path (.inl l) t) = N.B.b.edge l t)
    (join : ∀ t, f (T.G.path (.inr ()) t) =
      N.B.b.edge (m.X.letter i) (if (m.X.direction i).2 then t else σ t))
    (j : Fin m.faces) (p : m.pivotPos i H) (u v : List (m.pivotPos i H))
    (word : (P.finalPlan i H ess hi ho mat).w j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * (((P.finalPlan i H ess hi ho mat).w j).length : ℝ) =
      (v.length : ℝ) + (t : ℝ)) :
    N.B.disks.chart j (Rose.square s 0) =
      (f ((P.expandTarget H ess).walk T.G (m.expandStart H (m.includePos i H p)) t)).val := by
  rw [N.B.bottom,(P.finalPlan i H ess hi ho mat).word_interval N.B j p u v word t s time]
  change (N.B.b.edge (m.pivotStart i H p).1
    (if (m.pivotStart i H p).2 then t else σ t)).val = _
  rcases p with p|p
  · simp only [Plan.walk,includePos,Sum.map_inl,pivotStart,expandStart,old _ p.property]
    rfl
  · simp only [Plan.walk,includePos,Sum.map_inr,pivotStart,expandStart,join]
    by_cases h : m.W.start p.val ∈ H
    · simp [h,CyclicTowers.Counting.Diagram.letter]
    · cases hsign : (m.X.direction i).2 <;>
        simp [h,CyclicTowers.Counting.Diagram.opp,CyclicTowers.Counting.Diagram.letter,hsign]

end WhiteheadDirect.Model.Polygon
