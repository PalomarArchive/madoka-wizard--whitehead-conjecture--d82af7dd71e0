import WhiteheadDirect.Expansion
import WhiteheadDirect.PivotLeftSquare
import WhiteheadDirect.PivotRightSquare
import WhiteheadDirect.PivotNumber
import WhiteheadDirect.PivotAmbient
import WhiteheadDirect.Split

/-!
# The Whitehead move on a marked polygonal map

Both projections are constructed on a single expanded map. Each
contracts a matching and deletes exactly the corresponding constant
intervals. The new numbering uses the surviving occurrences and one
additional position per crossing turn.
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
    (hi : i ∈ H) (ho : m.X.opp i ∉ H) (mat : Matching m.X i H) :
    ∃ n : Model.{u}, Marked n ∧ Nonempty (PivotCounts m n i H) ∧ Expansion m n := by
  obtain ⟨v⟩ := m.has_vertex
  haveI : Nonempty (Fin m.vertices) := ⟨v⟩
  haveI : Nonempty (m.pivotV i H) := ⟨m.pivotPoint i H (v,true)⟩
  obtain ⟨S⟩ := Plan.space.{u} (P.expand H ess)
  obtain ⟨T⟩ := Plan.space.{u} (P.expandTarget H ess)
  obtain ⟨N⟩ := Plan.space.{u} (P.finalPlan i H ess hi ho mat)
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
  obtain ⟨q,s,hq,hs,right⟩ := P.rightSquare i H ess hi ho mat S N T g ge gd (Scale.build _ _ new)
  letI : CWComplex.Finite (univ : Set S.A.stage.carrier) := finite_internal _ S.A.finite
  obtain ⟨a,_⟩ := hp.equiv
  obtain ⟨b,_⟩ := hq.equiv
  have sc := connected_of_equiv (b.symm.trans a) m.sc
  obtain ⟨C⟩ := (P.finalPlan i H ess hi ho mat).index
  exact ⟨C.model N sc (.inr v),C.marked N sc (.inr v) (P.pivotAmbient i H hi ho),
    ⟨P.pivotCounts i H ess hi ho mat C N sc (.inr v)⟩,S.A.stage,T.A.stage,S.A.finite,
    T.A.finite,p,q,r,s,g,hp,hq,hs,left,right⟩

end WhiteheadDirect.Model.Polygon
