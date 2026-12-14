import WhiteheadDirect.ConseqCorrection
import WhiteheadDirect.Geometry
import WhiteheadDirect.Disks
import WhiteheadDirect.Matching
import WhiteheadDirect.BalanceCollapse
import WhiteheadDirect.ConseqCore

/-!
A numbered model of the map in §1. The source and target are actual
Hausdorff two-dimensional CW spaces. The markings include the incidence
arrays. Membership in the original target class is required at the
start of normalization. The algebraic invariant of a competing target
is requested in Presented, only once the elementary moves are done.
-/

open Topology CyclicTowers.Topology CyclicTowers.Counting CyclicTowers.Presentation
open Finset
namespace WhiteheadDirect
universe u

/-- All indices are finite, but there is no a priori bound on the number
of cells in a competing model. An occurrence belongs to exactly one word. -/
structure Model where
  src : Stage.{u}
  tgt : Stage.{u}
  sf : CWComplex.Finite src.carrier
  sc : ConnectedSpace src.carrier
  tf : CWComplex.Finite tgt.carrier
  f : C(src.carrier,tgt.carrier)
  onto : Function.Surjective f
  dirs : ℕ
  letters : ℕ
  vertices : ℕ
  edges : ℕ
  faces : ℕ
  positions : ℕ
  X : Diagram (Fin dirs) (Fin letters) (Fin vertices) (Fin edges) (Fin faces) (Fin positions)
  W : X.CyclicWords
  back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p)
  disks : Disks X W
  pos : ∀ j, 0 < X.k j
  /-- A terminal quotient consisting of a single point is allowed. -/
  incident : ¬ f.Nullhomotopic → Function.Surjective X.vertex
  vc : Nat.card (RelCWComplex.cell src.carrier 0) = vertices
  ec : Nat.card (RelCWComplex.cell src.carrier 1) = edges
  fc : Nat.card (RelCWComplex.cell src.carrier 2) = ∑ j, X.k j
  tv : Nat.card (RelCWComplex.cell tgt.carrier 0) = 1
  te : Nat.card (RelCWComplex.cell tgt.carrier 1) = letters
  tj : Nat.card (RelCWComplex.cell tgt.carrier 2) = faces

namespace Model

def complexity (m : Model) : Profile := profile m.X

def height (m : Model) : ℕ := univ.sup m.X.k

theorem bound (m : Model) (j : Fin m.faces) : m.X.k j ≤ m.height :=
  le_sup (f := m.X.k) (mem_univ j)

def NoZ (m : Model) : Prop :=
  ∃ x : m.src.carrier, ¬ MapsOntoZ (FundamentalGroup m.src.carrier x)

def Essential (m : Model) : Prop := ¬ m.f.Nullhomotopic

theorem euler (m : Model) (h : m.NoZ) (tree : TreePresentation m.src) :
    Fintype.card (Fin m.edges) < Fintype.card (Fin m.vertices) + ∑ j, m.X.k j := by
  obtain ⟨x,hx⟩ := h
  have he := tree.eulerBound x hx
  rw [m.ec,m.vc,m.fc] at he
  simpa only [Fintype.card_fin] using he

/-- A fold, component collapse or restriction to a retract. -/
theorem noZ_quotient {m n : Model.{u}} (p : C(m.src.carrier,n.src.carrier))
    (hs : Function.Surjective p) (paths : FoldPaths p) (h : m.NoZ) : n.NoZ := by
  obtain ⟨x,hx⟩ := h
  exact ⟨p x,fold_no_cyclic (A := m.src) (B := n.src) p m.sf m.sc hs paths x hx⟩

/-- An induced epimorphism is enough, even when there is no suitable
point-set quotient between the two CW representatives. -/
def Epi (A B : Stage.{u}) : Prop :=
  ∀ x : A.carrier, ∃ y : B.carrier,
    ∃ φ : FundamentalGroup A.carrier x →* FundamentalGroup B.carrier y, Function.Surjective φ

theorem Epi.pass {A B : Stage.{u}} (e : Epi A B) (x : A.carrier)
    (hx : ¬ MapsOntoZ (FundamentalGroup A.carrier x)) :
    ∃ y : B.carrier, ¬ MapsOntoZ (FundamentalGroup B.carrier y) := by
  obtain ⟨y,φ,hφ⟩ := e x
  refine ⟨y,?_⟩
  rintro ⟨χ,hχ⟩
  exact hx ⟨χ.comp φ,hχ.comp hφ⟩

/-- The factorization before minimization. A map to a homotopy-equivalent
target can always be postcomposed with its homotopy inverse. -/
def Represents (m : Model.{u}) (A B : Stage.{u}) (f : C(A.carrier,B.carrier)) : Prop :=
  ∃ (p : C(A.carrier,m.src.carrier)) (r : C(m.tgt.carrier,B.carrier)),
    (∀ x, Function.Surjective (FundamentalGroup.map p x)) ∧ f.Homotopic (r.comp (m.f.comp p))

theorem Represents.pass {m : Model.{u}} {A B : Stage.{u}} {f : C(A.carrier,B.carrier)}
    (h : m.Represents A B f) (x : A.carrier)
    (hx : ¬ MapsOntoZ (FundamentalGroup A.carrier x)) (hf : ¬ f.Nullhomotopic) :
    m.NoZ ∧ m.Essential := by
  obtain ⟨p,r,sur,h⟩ := h
  have e : Epi A m.src := fun a => ⟨p a,_,sur a⟩
  exact ⟨e.pass x hx,essential_of_factor p r h hf⟩

/-- Finite internal CW structures used in quotient statements. -/
theorem finite_internal (A : Stage) (h : CWComplex.Finite A.carrier) :
    letI := A.internal
    CWComplex.Finite (Set.univ : Set A.carrier) := by
  letI := A.internal
  apply CWComplex.finite_of_finite_cells
  exact CWComplex.finite_cells_of_finite (C := A.carrier) (finite := h)

end Model

/-- A reading includes the geometric realization by a bouquet and attached
squares. The presentation group is identified with the fundamental group
at the chosen basepoint. -/
structure Reading {F L : Type} (A : Stage) (r : F → FreeGroup L) where
  connected : ConnectedSpace A.carrier
  base : A.carrier
  iso : Old r ≃* FundamentalGroup A.carrier base
  realized : Rose.Realized A r

theorem Reading.contracts {F L : Type}
    {A : Stage.{u}} {r : F → FreeGroup L} (h : Reading A r)
    (triv : Subsingleton (Old r)) (bij : Function.Bijective (boundary ℤ r)) :
    ContractibleSpace A.carrier :=
  h.realized.contractible h.connected h.base h.iso.surjective.subsingleton bij

/-- (A) for a complex equipped with a compatible relative presentation.
The ambient type allows arbitrary cardinality. -/
theorem contracts_of_presentation {F L : Type} [Fintype F] [Fintype L]
    {A : Stage.{u}} {r : F → FreeGroup L} (h : Reading A r)
    (coef : Coefficients) (amb : Ambient.{u} r)
    (none : ¬ MapsOntoZ (FundamentalGroup A.carrier h.base)) :
    ContractibleSpace A.carrier := by
  have nq : ¬ MapsOntoZ (Old r) := by
    rintro ⟨φ,hφ⟩
    exact none ⟨φ.comp h.iso.symm.toMonoidHom,hφ.comp h.iso.symm.surjective⟩
  obtain ⟨triv,bij⟩ := amb.trivial coef (boundary_surjective_of_no_quotient r nq)
  exact h.contracts triv bij

end WhiteheadDirect
