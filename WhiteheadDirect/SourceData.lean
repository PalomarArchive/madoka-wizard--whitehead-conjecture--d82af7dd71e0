import WhiteheadDirect.FoldCell
import WhiteheadDirect.UnusedCell
import WhiteheadDirect.Reduction

/-!
# Reading actual cells of the source

An edge number identifies a CW one-cell. A label specifies the full
parametrized image of an oriented edge. Occurrences detect incidence
with the frontier of every two-cell. These local comparisons suffice to
construct the canonical fold and to obtain a bridge at each unused edge.
-/
open Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

abbrev End (m : Model) := Fin m.edges × Bool

def walk (m : Model) (edge : Fin m.edges ≃ RelCWComplex.cell m.src.carrier 1)
    (a : m.End) : C(I,m.src.carrier) :=
  letI := m.src.internal
  EdgeMap.oriented (X := m.src.carrier) (edge a.1) a.2

structure SourceData (m : Model.{u}) where
  edge : Fin m.edges ≃ RelCWComplex.cell m.src.carrier 1
  vertex : Fin m.vertices → m.src.carrier
  label : Fin m.dirs → C(I,m.tgt.carrier)
  starts : ∀ a, m.walk edge a 0 = vertex (m.X.vertex a)
  reads : ∀ a t, m.f (m.walk edge a t) = label (m.X.label a) t
  incidence : letI := m.src.internal
    ∀ (j : RelCWComplex.cell (Set.univ : Set m.src.carrier) 2) (e : Fin m.edges),
    ¬ Disjoint (RelCWComplex.cellFrontier 2 j) (RelCWComplex.openCell (C := (Set.univ : Set m.src.carrier)) 1 (edge e)) →
      m.disks.Uses e

namespace SourceData
variable {m : Model.{u}} (S : SourceData m)

theorem distinct {a b : m.End} (lab : m.X.label a = m.X.label b) (ne : a ≠ b) :
    S.edge a.1 ≠ S.edge b.1 := by
  rintro h
  obtain ⟨e,x⟩ := a
  obtain ⟨f,y⟩ := b
  obtain rfl : e = f := S.edge.injective h
  have inv : y = !x := by
    cases x <;> cases y <;> first | rfl | exact (ne rfl).elim
  subst y
  exact opposite_ne m.X _ ((m.disks.consistent e x).symm.trans lab.symm)

theorem pair {a b : m.End} (v : m.X.vertex a = m.X.vertex b)
    (lab : m.X.label a = m.X.label b) (ne : a ≠ b) :
    QuotientMoves.EdgePair (m.walk S.edge a) (m.walk S.edge b) := by
  letI := m.src.internal
  apply EdgeMap.edgePair (X := m.src.carrier) (S.distinct lab ne)
  exact (S.starts a).trans ((congrArg S.vertex v).trans (S.starts b).symm)

theorem equal_images {a b : m.End} (lab : m.X.label a = m.X.label b) :
    ∀ t, m.f (m.walk S.edge a t) = m.f (m.walk S.edge b t) := by
  intro t
  rw [S.reads,S.reads,lab]

/-- The remaining fold data identify the new marked map with the map
on the canonical compact quotient. -/
def AfterFold (n : Model.{u}) {a b : m.End} (v : m.X.vertex a = m.X.vertex b)
    (lab : m.X.label a = m.X.label b) (ne : a ≠ b) : Prop :=
  letI := m.sf
  letI : CompactSpace m.src.carrier := isCompact_iff_compactSpace.mp
    (CyclicTowers.CWStage.finite_compact m.src.carrier)
  let p := S.pair v lab ne
  ∃ (e : p.fold.space ≃ₜ n.src.carrier) (r : n.tgt.carrier ≃ₜ m.tgt.carrier),
    ∀ x, p.induced m.f (S.equal_images lab) x = r (n.f (e x))

theorem fold {n : Model.{u}} {a b : m.End} {v : m.X.vertex a = m.X.vertex b}
    {lab : m.X.label a = m.X.label b} {ne : a ≠ b} (w : S.AfterFold n v lab ne) :
    Fold m n := by
  apply QuotientFold.toFold
  exact ⟨_,_,S.pair v lab ne,S.equal_images lab,w⟩

def AfterCut (mark : Model.{u} → Prop) (e : Fin m.edges) : Prop :=
  letI := m.src.internal
  ∀ A B : CWComplex.Subcomplex (Set.univ : Set m.src.carrier),
    BridgeArc A B ((incl (EdgeMap.graph m.src.carrier)).comp (EdgeMap.path (X := m.src.carrier) (S.edge e))) →
      Piece mark m A ∧ Piece mark m B

theorem bridge {mark : Model.{u} → Prop} (z : m.NoZ) (e : Fin m.edges)
    (unused : ¬ m.disks.Uses e) (out : S.AfterCut mark e) : Bridge mark m := by
  letI := m.src.internal
  letI : CWComplex.Finite (Set.univ : Set m.src.carrier) := finite_internal _ m.sf
  letI := m.sc
  letI := m.src.localPathConnected
  have empty (j : RelCWComplex.cell (Set.univ : Set m.src.carrier) 2) :
      Disjoint (RelCWComplex.cellFrontier 2 j) (RelCWComplex.openCell (C := (Set.univ : Set m.src.carrier)) 1 (S.edge e)) :=
    Classical.byContradiction fun h => unused (S.incidence j e h)
  obtain ⟨x,hx⟩ := z
  have free := EdgeMap.freeArc_deleteEdge (X := m.src.carrier) m.src.dim (S.edge e) empty
  obtain ⟨A,B,h⟩ := free.bridge (Period.lift x hx)
  exact ⟨A,B,⟨_,h⟩,out A B h⟩

end SourceData
end WhiteheadDirect.Model
