import WhiteheadDirect.Normalization
import WhiteheadDirect.FiniteImage
import WhiteheadDirect.Bridge
import WhiteheadDirect.Howie

/-!
Direct reduction of the map problem in §§1–4. The geometry is exposed
as a list of construction problems. The choice of an optimal essential
map, the reductions forced by optimality and the final contradiction
are theorems. No covering tower is used to get a minimal representative.
-/

open Topology CyclicTowers.Topology CyclicTowers.Counting
open Finset
namespace WhiteheadDirect
universe u

namespace Model

/-- The selected piece can be reparametrized by a homotopy equivalence,
and the new target can be restricted to the image. -/
def Piece (mark : Model.{u} → Prop) (m : Model.{u}) (D : Set m.src.carrier) : Prop :=
  ¬ (m.f.comp (incl D)).Nullhomotopic →
    ∃ (n : Model.{u}) (k' : Fin m.faces → ℕ)
      (e : ContinuousMap.HomotopyEquiv D n.src.carrier) (r : C(n.tgt.carrier,m.tgt.carrier)),
      mark n ∧ n.height ≤ m.height ∧ (∀ j, k' j ≤ m.X.k j) ∧ n.edges < m.edges ∧
      n.complexity = bridgeProfile m.X k' ∧
      (m.f.comp (incl D)).Homotopic (r.comp (n.f.comp e.toFun))

def Bridge (mark : Model.{u} → Prop) (m : Model.{u}) : Prop :=
  letI := m.src.internal
  ∃ (A B : CWComplex.Subcomplex (Set.univ : Set m.src.carrier)), IsBridge A B ∧
    Piece mark m A ∧ Piece mark m B

theorem impossible_piece {mark : Model.{u} → Prop} {m : Model.{u}}
    (best : Optimal (bad mark) complexity height edges m) (z : m.NoZ)
    (D : Set m.src.carrier) (piece : Piece mark m D)
    (ret : ∃ r : C(m.src.carrier,D), r.comp (incl D) = ContinuousMap.id D)
    (ess : ¬ (m.f.comp (incl D)).Nullhomotopic) : False := by
  obtain ⟨r,hr⟩ := ret
  obtain ⟨n,k',e,g,mk,small,le,lt,prof,comm⟩ := piece ess
  have retract : ((e.toFun.comp r).comp ((incl D).comp e.invFun)).Homotopic
      (ContinuousMap.id n.src.carrier) := by
    change (e.toFun.comp ((r.comp (incl D)).comp e.invFun)).Homotopic _
    rw [hr]
    exact e.right_inv
  obtain ⟨x,hx⟩ := z
  have noZ : n.NoZ := ⟨_,retract_no_cyclic (A:=m.src) (B:=n.src) _ _
    retract m.sc n.sc x hx⟩
  have b : n ∈ bad mark := ⟨mk,noZ,essential_of_factor e.toFun g comm ess⟩
  apply best.excludes b small
  rw [prof]
  exact bridge_improves m.X _ k' le lt

theorem impossible_bridge {mark : Model.{u} → Prop} {m : Model.{u}}
    (best : Optimal (bad mark) complexity height edges m) (z : m.NoZ)
    (ess : m.Essential) (br : Bridge mark m) : False := by
  letI := m.src.internal
  letI : CWComplex.Finite (Set.univ : Set m.src.carrier) := finite_internal _ m.sf
  obtain ⟨A,B,h,a,b⟩ := br
  obtain ⟨ra,rb⟩ := bridge_retractions A B h
  rcases bridge_essential A B h ess with left|right
  · exact impossible_piece best z _ a ra left
  · exact impossible_piece best z _ b rb right

/-- The remaining constructions in §1. We ask for an actual fold square
and a collar projection. For a bridge we ask for the two pieces, without
specifying which restriction remains essential. -/
structure ElementaryMoves (mark : Model.{u} → Prop) (m : Model.{u}) : Prop where
  fold : ∀ a b, m.X.vertex a = m.X.vertex b → m.X.label a = m.X.label b → a ≠ b →
    ∃ n : Model.{u}, mark n ∧ n.height ≤ m.height ∧ n.complexity = m.complexity ∧
      n.edges < m.edges ∧ Fold m n
  cancel : m.X.LocallyInjective → ∀ p, m.W.start (m.W.next p) = m.X.opp (m.W.start p) →
    (∀ t, t < m.X.k (m.X.owner p) →
      m.disks.endAt (m.W.next p) t = reverseEnd (m.disks.endAt p t)) →
    ∃ n : Model.{u}, mark n ∧ n.height ≤ m.height ∧
      n.complexity = cancelProfile m.X {p,m.W.next p} ∧ Projects m n
  bridge : m.X.LocallyInjective → (∀ p, m.W.start (m.W.next p) ≠ m.X.opp (m.W.start p)) →
    ∀ e, ¬ m.disks.Uses e → Bridge mark m

/-- Local injectivity, reduced cyclic words and the absence of unused
edges are *deduced* for the chosen minimal competitor. -/
theorem normalized {mark : Model.{u} → Prop} {m : Model.{u}}
    (best : Optimal (bad mark) complexity height edges m) (z : m.NoZ) (ess : m.Essential)
    (moves : ElementaryMoves mark m) :
    m.X.LocallyInjective ∧ m.X.Turns ∧ ∀ e, m.disks.Uses e := by
  have loc : m.X.LocallyInjective := by
    intro a b hv hl
    by_contra ne
    obtain ⟨n,hn,le,prof,fewer,sq⟩ := moves.fold a b hv hl ne
    have mem : n ∈ bad mark := ⟨hn,sq.pass z ess⟩
    apply best.excludes mem le
    rw [prof]
    exact fold_improves _ _ fewer
  have red : ∀ p, m.W.start (m.W.next p) ≠ m.X.opp (m.W.start p) := by
    intro p inv
    obtain ⟨n,hn,le,prof,sq⟩ := moves.cancel loc p inv (m.disks.inverse_lifts loc p inv)
    have mem : n ∈ bad mark := ⟨hn,sq.pass z ess⟩
    apply best.excludes mem le
    rw [prof]
    exact Or.inl (cancel_improves m.X m.bound _
      ⟨_,p,(m.W.occurs _ _).mpr rfl,mem_insert_self _ _,m.pos _⟩)
  have used : ∀ e, m.disks.Uses e := by
    intro e
    by_contra unused
    exact impossible_bridge best z ess (moves.bridge loc red e unused)
  exact ⟨loc,m.disks.turns m.back (m.incident ess) used red,used⟩

end Model

/-- Concrete geometric requirements which remain to be constructed
for some marking predicate. None of the clauses presupposes minimality. -/
structure PolygonalRules (mark : Model.{u} → Prop) : Prop where
  normalize : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → CWComplex.Finite B.carrier →
    ∀ A : Stage.{u}, CWComplex.Finite A.carrier → ConnectedSpace A.carrier →
    ∀ f : C(A.carrier,B.carrier),
      ∃ m : Model.{u}, mark m ∧ m.NormalForm A B f
  elementary : ∀ m, mark m → m.NoZ → m.Essential → Model.ElementaryMoves mark m
  graphs : ∀ m, mark m → m.NoZ → m.Essential → m.X.LocallyInjective → m.X.Turns →
    (∀ e, m.disks.Uses e) → ∃ Y : Presented.{u} m.X, Model.GraphMoves mark m Y

theorem no_counterexamples {mark : Model.{u} → Prop}
    (coef : Coefficients) (rules : PolygonalRules mark) :
    Model.bad mark = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro m hm
  obtain ⟨n,hn,opt⟩ := exists_optimal (Model.bad mark) ⟨m,hm⟩
    Model.complexity Model.height Model.edges (fun n _ => valid_profile n.X)
  obtain ⟨loc,t,used⟩ := Model.normalized opt hn.2.1 hn.2.2 (rules.elementary n hn.1 hn.2.1 hn.2.2)
  obtain ⟨Y,moves⟩ := rules.graphs n hn.1 hn.2.1 hn.2.2 loc t used
  exact Model.graph_contradiction coef Y hn.2.1 hn.2.2
    opt.minimal loc t moves

theorem direct_of_coefficients {mark : Model.{u} → Prop}
    (coef : Coefficients) (rules : PolygonalRules mark) :
    DirectTheorem.{u} := by
  intro B hB A hf hc a hz f
  by_contra h
  obtain ⟨T,ht,fin,g,r,eq⟩ := finite_target (A := A) hB hf f
  have hg : ¬ g.Nullhomotopic := fun hn => h (eq.symm ▸ hn.comp_right r)
  obtain ⟨m,marked,rep⟩ := rules.normalize T ht fin A hf hc g
  have mem : m ∈ Model.bad mark := ⟨marked,rep.pass a hz hg⟩
  rw [no_counterexamples coef rules] at mem
  exact mem

theorem direct {mark : Model.{u} → Prop}
    (howie : Howie) (rules : PolygonalRules mark) :
    DirectTheorem.{u} :=
  direct_of_coefficients howie.coefficients rules

end WhiteheadDirect
