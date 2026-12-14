module

public import WhiteheadDirect.OrientedEdge
public import WhiteheadDirect.Model

/-!
# Reading the edges and corners of the source
-/
@[expose] public section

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
  label : Fin m.dirs → C(I,m.tgt.carrier)
  starts : ∀ a, m.walk edge a 0 = m.vertexPoint (m.X.vertex a)
  reads : ∀ a t, m.f (m.walk edge a t) = label (m.X.label a) t
  incidence : letI := m.src.internal
    ∀ (j : RelCWComplex.cell (Set.univ : Set m.src.carrier) 2) (e : Fin m.edges),
    ¬ Disjoint (RelCWComplex.cellFrontier 2 j) (RelCWComplex.openCell (C := (Set.univ : Set m.src.carrier)) 1 (edge e)) →
      m.disks.Uses e

end WhiteheadDirect.Model
