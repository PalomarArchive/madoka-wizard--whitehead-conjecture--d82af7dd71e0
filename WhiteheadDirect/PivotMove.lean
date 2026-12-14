import WhiteheadDirect.Moves
import WhiteheadDirect.PivotLeftSquare
import WhiteheadDirect.PivotRightSquare
import WhiteheadDirect.PivotNumber
import WhiteheadDirect.PivotAmbient
import WhiteheadDirect.Split

/-!
# The Whitehead move on a marked polygonal map

Both projections are constructed on a single expanded map. The old
source is recovered by contracting the joining edges. For the new
source we collapse each component over the pivot edge to one vertex.
The new numbering uses the surviving occurrences and one additional
position per crossing turn.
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
theorem pivot (ess : m.Essential) (i : Fin m.dirs) (H : Finset (Fin m.dirs))
    (hi : i ∈ H) (ho : m.X.opp i ∉ H) :
    ∃ n : Model.{u}, Marked n ∧ Nonempty (PivotCounts m n i H) ∧
      (m.NoZ → n.NoZ ∧ n.Essential) := by
  obtain ⟨v⟩ := m.has_vertex
  haveI : Nonempty (Fin m.vertices) := ⟨v⟩
  haveI : Nonempty (m.pivotV i H) := ⟨m.pivotPoint i H (v,true)⟩
  obtain ⟨S⟩ := Plan.space.{u} (P.expand H ess)
  obtain ⟨T⟩ := Plan.space.{u} (P.expandTarget H ess)
  obtain ⟨N⟩ := Plan.space.{u} (P.finalPlan i H ess hi ho)
  obtain ⟨g,ge,gd⟩ := P.expandedMap H ess S T
  have old (j : Fin m.faces) : (P.expandWords H j).filter (m.oldKeep H) ≠ [] := by
    change ((P.expand H ess).w j).filter _ ≠ []
    rw [P.old_list]
    simpa only [ne_eq,List.map_eq_nil_iff] using P.nonempty_word j
  have new (j : Fin m.faces) : (P.expandWords H j).filter (m.newKeep i H) ≠ [] := by
    change ((P.expand H ess).w j).filter _ ≠ []
    rw [P.new_list]
    simpa only [ne_eq,List.map_eq_nil_iff] using P.pivot_nonempty i H hi ho j
  obtain ⟨p,r,hp,left⟩ := P.leftSquare H ess S T g ge gd (Scale.build _ _ old)
  obtain ⟨q,s,hq,paths,hs,right⟩ := P.rightSquare i H ess hi ho S N T g ge gd (Scale.build _ _ new)
  let : CWComplex.Finite (univ : Set S.A.stage.carrier) := finite_internal _ S.A.finite
  let : CWComplex.Finite (univ : Set T.A.stage.carrier) := finite_internal _ T.A.finite
  obtain ⟨a,rfl⟩ := hp.equiv
  obtain ⟨b,rfl⟩ := hs.equiv
  let hc : ConnectedSpace S.A.stage.carrier := connected_of_equiv a m.sc
  have sc := hq.connectedSpace q.continuous
  obtain ⟨C⟩ := (P.finalPlan i H ess hi ho).index
  refine ⟨C.model N sc (.inr v),C.marked N sc (.inr v) (P.pivotAmbient i H hi ho),
    ⟨P.pivotCounts i H ess hi ho C N sc (.inr v)⟩,?_⟩
  rintro ⟨x,hx⟩
  have none := retract_no_cyclic (A := m.src) (B := S.A.stage) a.invFun a.toFun
    a.left_inv m.sc hc x hx
  have essential : ¬ g.Nullhomotopic := essential_of_projection a r (by rw [left]) ess
  exact ⟨⟨_,quotient_no_cyclic (A := S.A.stage) (B := N.A.stage) q S.A.finite hc hq paths _ none⟩,
    essential_of_square (g := N.f) q b (by rw [right]) essential⟩

end WhiteheadDirect.Model.Polygon
