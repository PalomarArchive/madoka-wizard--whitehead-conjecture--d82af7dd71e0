import WhiteheadDirect.TargetData

/-!
# A supported subpresentation as the target of a restricted map

The ambient rose gives the subspace topology, CW structure and indexing
of each cell of the selected target. The path and word data are expressed
using arbitrary index types for the retained letters and faces.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.TargetData
universe u

variable {m : Model.{u}} (T : TargetData m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (h : Supported m.X F L)

def sideStage : Stage.{u} :=
  letI := Rose.Charts.cw T.marking
  subspaceStage (E := m.tgt.carrier)
    (Rose.Charts.no_cells (J := Fin m.faces) (L := Fin m.letters))
    (T.marking.subcomplex F L (T.support F L h))

theorem sideFinite : CWComplex.Finite (T.sideStage F L h).carrier := by
  letI := Rose.Charts.cw T.marking
  letI : CWComplex.Finite (univ : Set m.tgt.carrier) := T.marking.finiteCW
  let D := T.marking.subcomplex F L (T.support F L h)
  change CWComplex.Finite (D : Set m.tgt.carrier)
  infer_instance

section Cells
open Rose.Charts

theorem sideVertex : Nat.card (RelCWComplex.cell (T.sideStage F L h).carrier 0) = 1 := by
  change Nat.card (Rose.Marking.retained.{u} F L 0) = 1
  letI : Unique (Rose.Marking.retained.{u} F L 0) := {
    default := ⟨Cell.point,trivial⟩
    uniq := by
      rintro ⟨i,_⟩
      cases i
      rfl }
  exact Nat.card_unique

def sideEdges : ↥L ≃ RelCWComplex.cell (T.sideStage F L h).carrier 1 := by
  change ↥L ≃ Rose.Marking.retained.{u} F L 1
  exact {
    toFun l := ⟨Cell.edge l.val,l.property⟩
    invFun i := by
      rcases i with ⟨i,hi⟩
      cases i with
      | edge l => exact ⟨l,hi⟩
    left_inv _ := rfl
    right_inv := by
      rintro ⟨i,_⟩
      cases i
      rfl }

def sideFaces : ↥F ≃ RelCWComplex.cell (T.sideStage F L h).carrier 2 := by
  change ↥F ≃ Rose.Marking.retained.{u} F L 2
  exact {
    toFun j := ⟨Cell.face j.val,j.property⟩
    invFun i := by
      rcases i with ⟨i,hi⟩
      cases i with
      | face j => exact ⟨j,hi⟩
    left_inv _ := rfl
    right_inv := by
      rintro ⟨i,_⟩
      cases i
      rfl }

end Cells

variable {J B : Type} (face : J ≃ ↥F) (letter : B ≃ ↥L)

structure SideRoseData where
  disks : Attachment (T.sideStage F L h).carrier J 2
  pt : disks.lower
  b : Rose.Bouquet B pt
  loop : J → Path pt pt
  bottom : ∀ j t, disks.chart j (Rose.square t 0) = (loop j t).val
  sides : ∀ j s t, s = 0 ∨ s = 1 ∨ t = 1 → disks.chart j (Rose.square s t) = pt.val
  charts : ∀ j z, (disks.chart j z).val = T.disks.chart (face j).val z
  edges : ∀ a t, (b.edge a t).val.val = (T.marking.b.edge (letter a).val t).val
  origin : pt.val.val = T.marking.pt.val
  reads : ∀ r : J → FreeGroup B,
    (∀ j, FreeGroup.map (fun a => (letter a).val) (r j) =
      readWord m.X ((T.positions (face j).val).map m.W.start)) →
    ∀ j, FreeGroup.lift (fun l => Rose.cls (b.edge l)) (r j) = Rose.cls (loop j)

end WhiteheadDirect.Model.TargetData
