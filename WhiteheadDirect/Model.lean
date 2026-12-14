module

public import WhiteheadDirect.EdgeMap
public import WhiteheadDirect.ConseqCorrection
public import WhiteheadDirect.Geometry
public import WhiteheadDirect.Disks
public import WhiteheadDirect.MixedEdges
public import WhiteheadDirect.Complexity
public import WhiteheadDirect.BalanceCollapse
public import WhiteheadDirect.ConseqCore

/-!
# Reduced combinatorial maps

We number the cells of the finite source and the one-vertex target.
The polygonal marking relates these indices to the actual attaching maps.
-/

@[expose] public section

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
  vert : Fin vertices ≃ RelCWComplex.cell src.carrier 0

namespace Model

def complexity (m : Model) : Profile := profile m.X

def height (m : Model) : ℕ := univ.sup m.X.k

theorem bound (m : Model) (j : Fin m.faces) : m.X.k j ≤ m.height :=
  le_sup (f := m.X.k) (mem_univ j)

def NoZ (m : Model) : Prop :=
  ∃ x : m.src.carrier, ¬ MapsOntoZ (FundamentalGroup m.src.carrier x)

def Essential (m : Model) : Prop := ¬ m.f.Nullhomotopic

/-- The chosen numbering identifies each vertex with its actual point. -/
noncomputable def vertexPoint (m : Model) (i : Fin m.vertices) : m.src.carrier :=
  letI := m.src.internal
  (EdgeMap.point (X := m.src.carrier) (m.vert i)).val

theorem has_vertex (m : Model) : Nonempty (Fin m.vertices) := by
  obtain ⟨x⟩ := m.sc.toNonempty
  let := m.src.internal
  obtain ⟨v⟩ := EdgeMap.vertex_nonempty (X := m.src.carrier) m.src.dim x
  exact ⟨m.vert.symm v⟩

/-- A component collapse preserves the absence of a cyclic quotient. -/
theorem noZ_quotient {m n : Model.{u}} (p : C(m.src.carrier,n.src.carrier))
    (hs : Function.Surjective p) (paths : PathConnectedFibres p) (h : m.NoZ) : n.NoZ := by
  obtain ⟨x,hx⟩ := h
  exact ⟨p x,quotient_no_cyclic (A := m.src) (B := n.src) p m.sf m.sc hs paths x hx⟩

/-- Finite internal CW structures used in quotient statements. -/
theorem finite_internal (A : Stage) (h : CWComplex.Finite A.carrier) :
    letI := A.internal
    CWComplex.Finite (Set.univ : Set A.carrier) := by
  let := A.internal
  apply CWComplex.finite_of_finite_cells
  exact CWComplex.finite_cells_of_finite (C := A.carrier) (finite := h)

end Model

end WhiteheadDirect
