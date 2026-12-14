import WhiteheadDirect.Constructions
import WhiteheadDirect.FoldPolygon
import WhiteheadDirect.BridgeProfile
import WhiteheadDirect.ShortNumber
import WhiteheadDirect.SidePolygon
import WhiteheadDirect.ProperSupport
import WhiteheadDirect.PointModel
import WhiteheadDirect.Cancel
import WhiteheadDirect.PivotMove

/-!
# Polygonal rules for the fixed geometric marking

The three elementary moves (fold, cancellation and restriction to a
side of a bridge) are constructed from the actual charts. Splitting
either relabels the map or adds one parallel bigon per mixed edge.
The Whitehead move uses a common expansion and two forest collapses.
Balanced deletion uses rational spanning and the quotient map of
ambient groups. All geometric rules are independent of the coefficient theorem.
-/
open Topology CyclicTowers.Topology CyclicTowers.Counting
namespace WhiteheadDirect
universe u

namespace Model.Polygon
variable {m : Model.{u}}

theorem bridge (P : Polygon m) (ess : m.Essential) (e : Fin m.edges) :
    P.src.AfterCut Marked e :=
  P.afterCut_of_restriction e (fun A ca _ => P.restrict ess A ca)

theorem balanced (P : Polygon m) (ess : m.Essential)
    (used : ∀ e, m.disks.Uses e) (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters))
    (_ne : F.Nonempty) (hs : Supported m.X F L) (eq : F.card = L.card)
    (short : ∀ j, j ∉ F → Deletion.shorten m.X L (P.tgt.presented.words j) ≠ []) :
    P.tgt.AfterCollapse Marked F L hs := by
  intro hc
  obtain ⟨S⟩ := P.shorten F L hs short
  have proper := P.properSupport F L hs ess used hc
  obtain ⟨N,⟨A⟩⟩ := S.number eq short proper
  exact ⟨N.model,⟨A.polygon⟩,N.reindex.height,N.reindex.complexity,N.component⟩

theorem elementary (P : Polygon m) (ess : m.Essential) :
    ElementaryData Marked P.src where
  fold a b v lab ne := by
    obtain ⟨n,mk,ht,eq,lt,w⟩ := P.fold ess a b v lab ne
    exact ⟨n,mk,ht.le,eq,lt,w⟩
  cancel _ p inv lift := by
    obtain ⟨n,mk,⟨idx⟩,w⟩ := P.cancel p inv lift
    exact ⟨n,mk,idx.height_le,idx.profile_eq,w⟩
  bridge _ _ e _ := P.bridge ess e

theorem graphs (P : Polygon m) (ess : m.Essential)
    (used : ∀ e, m.disks.Uses e) : GraphData Marked P.tgt where
  collapse := P.balanced ess used
  pivot i H hi ho matchEdges := by
    obtain ⟨n,mk,⟨idx⟩,w⟩ := P.pivot ess i H hi ho matchEdges
    exact ⟨n,mk,idx.height_le,idx.profile_eq,w⟩
  split i H sub early late := by
    obtain ⟨n,mk,⟨idx⟩,w⟩ := P.split i H sub early late
    exact ⟨n,mk,idx.height,idx.complexity,w⟩

end Model.Polygon

/-- The initial step is supplied by the relative CW replacement in ReplaceCW. -/
structure PolygonalConstruction : Prop where
  normalize : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → CWComplex.Finite B.carrier →
    ∀ A : Stage.{u}, CWComplex.Finite A.carrier → ConnectedSpace A.carrier →
    ∀ f : C(A.carrier,B.carrier), ¬ f.Nullhomotopic →
      ∃ m : Model.{u}, m.Marked ∧ m.NormalForm A B f

theorem PolygonalConstruction.geometric (d : PolygonalConstruction.{u}) :
    GeometricData Model.Marked.{u} where
  normalize B hb fb A fa ca f := by
    by_cases h : f.Nullhomotopic
    · exact EmptyDiagram.normalize ca h
    · exact d.normalize B hb fb A fa ca f h
  sourceCells m h _ e := by
    obtain ⟨P⟩ := h
    exact ⟨P.src,P.elementary e⟩
  targetCells m h _ e _ _ used := by
    obtain ⟨P⟩ := h
    exact ⟨P.tgt,P.graphs e used⟩

theorem PolygonalConstruction.rules (d : PolygonalConstruction.{u}) :
    PolygonalRules Model.Marked.{u} := d.geometric.rules

theorem PolygonalConstruction.direct (d : PolygonalConstruction.{u}) (coef : Coefficients) :
    DirectTheorem.{u} := d.geometric.direct coef

end WhiteheadDirect
