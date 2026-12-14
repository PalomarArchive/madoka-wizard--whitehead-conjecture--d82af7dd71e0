import WhiteheadDirect.CollapseCharts

/-!
# Restricting characteristic maps to a source subcomplex

A subcomplex inherits all the retained characteristic maps. The internal
CW structure on its own carrier has exactly the same parametrizations on
closed disks, hence on full oriented paths, including their endpoints.
-/
open Set Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

attribute [local instance] Stage.internal

variable (m : Model.{u}) (A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier))

def sideStage : Stage.{u} :=
  subspaceStage (E := m.src.carrier) m.src.dim A

theorem sideFinite : CWComplex.Finite (m.sideStage A).carrier := by
  letI : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  change CWComplex.Finite (A : Set m.src.carrier)
  infer_instance

def sideCells (n : ℕ) :
    Fin (Nat.card (A.I n)) ≃ RelCWComplex.cell (m.sideStage A).carrier n := by
  letI := m.sideFinite A
  letI : Finite (RelCWComplex.cell (m.sideStage A).carrier n) := RelCWComplex.FiniteType.finite_cell n
  exact (Finite.equivFin (RelCWComplex.cell (m.sideStage A).carrier n)).symm

theorem sideMap (n : ℕ) (i : A.I n) (z : Disk n) :
    (RelCWComplex.map (C := (univ : Set (m.sideStage A).carrier)) n i z.val).val =
      RelCWComplex.map (C := (univ : Set m.src.carrier)) n i.val z.val :=
  RetainedCW.internal_value (m.sideStage A) n i z.val
    (A.closedCell_subset_of_mem i.property ⟨z.val,z.property,rfl⟩)

theorem sideOriented (i : A.I 1) (b : Bool) (t : I) :
    (EdgeMap.oriented (X := (m.sideStage A).carrier) i b t).val =
      EdgeMap.oriented (X := m.src.carrier) i.val b t := by
  cases b with
  | false => exact m.sideMap A 1 i (TwoSphere.pack (fun _ : Fin 1 => unitInterval.symm t))
  | true => exact m.sideMap A 1 i (TwoSphere.pack (fun _ : Fin 1 => t))

theorem sideChart (j : A.I 2) (z : Disk 2) :
    (Polygon.chart (m.sideStage A) j z).val = m.faceAt j.val z :=
  m.sideMap A 2 j z

theorem sidePoint (v : A.I 0) :
    (EdgeMap.point (X := (m.sideStage A).carrier) v).val.val =
      (EdgeMap.point (X := m.src.carrier) v.val).val :=
  m.sideMap A 0 v (diskCenter 0)

end WhiteheadDirect.Model
