import WhiteheadDirect.SourceData
import WhiteheadDirect.TargetData
import WhiteheadDirect.Expansion

/-!
# Assembling the geometric constructions

The inputs left here concern the initial approximation, cell structures
and counts of the new marked maps, and the diagrams for the two collar
operations. No reading of the source fundamental group is assumed.
-/
open Topology CyclicTowers.Topology CyclicTowers.Counting
open Finset
namespace WhiteheadDirect
universe u

namespace Model

structure ElementaryData (mark : Model.{u} → Prop) {m : Model.{u}} (S : SourceData m) : Prop where
  fold : ∀ a b (v : m.X.vertex a = m.X.vertex b)
    (lab : m.X.label a = m.X.label b) (ne : a ≠ b),
    ∃ n : Model.{u}, mark n ∧ n.height ≤ m.height ∧ n.complexity = m.complexity ∧
      n.edges < m.edges ∧ S.AfterFold n v lab ne
  cancel : m.X.LocallyInjective → ∀ p, m.W.start (m.W.next p) = m.X.opp (m.W.start p) →
    (∀ t, t < m.X.k (m.X.owner p) →
      m.disks.endAt (m.W.next p) t = reverseEnd (m.disks.endAt p t)) →
    ∃ n : Model.{u}, mark n ∧ n.height ≤ m.height ∧
      n.complexity = cancelProfile m.X {p,m.W.next p} ∧ Projects m n
  bridge : m.X.LocallyInjective → (∀ p, m.W.start (m.W.next p) ≠ m.X.opp (m.W.start p)) →
    ∀ e, ¬ m.disks.Uses e → S.AfterCut mark e

theorem ElementaryData.moves {mark : Model.{u} → Prop} {m : Model.{u}}
    {S : SourceData m} (d : ElementaryData mark S) (z : m.NoZ) : ElementaryMoves mark m where
  fold a b v lab ne := by
    obtain ⟨n,h,k,p,lt,w⟩ := d.fold a b v lab ne
    exact ⟨n,h,k,p,lt,S.fold w⟩
  cancel := d.cancel
  bridge loc red e unused := S.bridge z e unused (d.bridge loc red e unused)

structure GraphData (mark : Model.{u} → Prop) {m : Model.{u}} (T : TargetData m) : Prop where
  collapse : ∀ (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters)),
    F.Nonempty → ∀ h : Supported m.X F L, F.card = L.card →
    (∀ j, j ∉ F → Deletion.shorten m.X L (T.presented.words j) ≠ []) →
    T.AfterCollapse mark F L h
  pivot : ∀ i H, i ∈ H → m.X.opp i ∉ H → Matching m.X i H →
    ∃ n : Model.{u}, mark n ∧ n.height ≤ m.height ∧ n.complexity = moveProfile m.X H i ∧
      Expansion m n
  split : ∀ i H, H ⊆ m.X.occ (m.X.letter i) → H.Nonempty →
    (m.X.occ (m.X.letter i) \ H).Nonempty →
    ∃ n : Model.{u}, mark n ∧ n.height ≤ max m.height (mixedEdges m.X i H).card ∧
      n.complexity = splitProfile m.X (m.X.letter i) H (mixedEdges m.X i H).card ∧
      Projects m n

theorem GraphData.moves {mark : Model.{u} → Prop} {m : Model.{u}}
    {T : TargetData m} (d : GraphData mark T) : GraphMoves mark m T.presented where
  collapse F L ne hs eq r compat short := T.collapse (d.collapse F L ne hs eq short) r compat
  pivot i H hi ho matchEdges := by
    obtain ⟨n,mk,le,h,w⟩ := d.pivot i H hi ho matchEdges
    exact ⟨n,mk,le,h,w.projects⟩
  split := d.split

end Model

/-- A concrete route to the three abstract rules. The marking predicate
can keep any further compatibility of charts needed by the construction. -/
structure GeometricData (mark : Model.{u} → Prop) : Prop where
  normalize : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → CWComplex.Finite B.carrier →
    ∀ A : Stage.{u}, CWComplex.Finite A.carrier → ConnectedSpace A.carrier →
    ∀ f : C(A.carrier,B.carrier),
      ∃ m : Model.{u}, mark m ∧ m.NormalForm A B f
  sourceCells : ∀ m, mark m → m.NoZ → m.Essential →
    ∃ S : Model.SourceData m, Model.ElementaryData mark S
  targetCells : ∀ m, mark m → m.NoZ → m.Essential → m.X.LocallyInjective → m.X.Turns →
    (∀ e, m.disks.Uses e) → ∃ T : Model.TargetData m, Model.GraphData mark T

variable {mark : Model.{u} → Prop}

theorem GeometricData.rules (d : GeometricData mark) : PolygonalRules mark where
  normalize := d.normalize
  elementary m h z e := by
    obtain ⟨_,w⟩ := d.sourceCells m h z e
    exact w.moves z
  graphs m h z e loc turns used := by
    obtain ⟨T,w⟩ := d.targetCells m h z e loc turns used
    exact ⟨T.presented,w.moves⟩

theorem GeometricData.direct (d : GeometricData mark) (coef : Coefficients) :
    DirectTheorem.{u} :=
  direct_of_coefficients coef d.rules

end WhiteheadDirect
