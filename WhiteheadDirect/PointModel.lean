import WhiteheadDirect.Polygon
import WhiteheadDirect.EmptyDiagram

/-!
# A marked point and normalization of nullhomotopic maps

The graph, disks and presentation are empty. The quotient of a nonempty
source onto the point has a section, so it is a source projection.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
noncomputable section
namespace WhiteheadDirect.EmptyDiagram
universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [Subsingleton Y]

def attachment (Y : Type u) [TopologicalSpace Y] [T2Space Y] [Subsingleton Y] :
    Attachment Y (Fin 0) 2 where
  lower := univ
  closed_lower := isClosed_univ
  chart := Fin.elim0
  boundary j := Fin.elim0 j
  interior j := Fin.elim0 j
  disjoint j := Fin.elim0 j
  quotient := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_sigma fun j => Fin.elim0 j⟩)
    exact fun y => ⟨.inl ⟨y,mem_univ y⟩,rfl⟩

def marking (x : Y) :
    Rose.Marking (attachment Y) (fun j => readWord X ((positions j).map W.start)) where
  pt := ⟨x,mem_univ x⟩
  b := {
    edge := Fin.elim0
    away j := Fin.elim0 j
    disjoint j := Fin.elim0 j
    quotient := by
      refine IsQuotientMap.of_surjective_continuous ?_
        (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun j => Fin.elim0 j⟩)
      exact fun _ => ⟨.inl (),Subsingleton.elim _ _⟩ }
  loop := Fin.elim0
  reads j := Fin.elim0 j
  bottom j := Fin.elim0 j
  sides j := Fin.elim0 j

abbrev One := PUnit.{u+1}

def stage : Stage.{u} where
  ambient := One.{u}
  carrier := univ
  cw := Rose.Charts.cw (marking PUnit.unit)
  dim := Rose.Charts.no_cells (J := Fin 0) (L := Fin 0)

def pt : stage.{u}.carrier := ⟨PUnit.unit,mem_univ _⟩

instance single : Subsingleton stage.{u}.carrier :=
  inferInstanceAs (Subsingleton (univ : Set One.{u}))

instance connected : ConnectedSpace stage.{u}.carrier :=
  inferInstanceAs (ConnectedSpace (univ : Set One.{u}))

theorem finite : CWComplex.Finite stage.{u}.carrier :=
  (marking (PUnit.unit : One.{u})).finiteCW

private instance vertex : Unique (RelCWComplex.cell stage.{u}.carrier 0) where
  default := Rose.Charts.Cell.point
  uniq i := by
    change Rose.Charts.Cell.{u} (Fin 0) (Fin 0) 0 at i
    cases i
    rfl

private instance edges : IsEmpty (RelCWComplex.cell stage.{u}.carrier 1) := by
  change IsEmpty (Rose.Charts.Cell.{u} (Fin 0) (Fin 0) 1)
  constructor
  intro i
  cases i with
  | edge j => exact Fin.elim0 j

private instance faces : IsEmpty (RelCWComplex.cell stage.{u}.carrier 2) := by
  change IsEmpty (Rose.Charts.Cell.{u} (Fin 0) (Fin 0) 2)
  constructor
  intro i
  cases i with
  | face j => exact Fin.elim0 j

def model : Model.{u} where
  src := stage
  tgt := stage
  sf := finite
  sc := connected
  tf := finite
  f := ContinuousMap.id _
  onto := Function.surjective_id
  dirs := 0
  letters := 0
  vertices := 1
  edges := 0
  faces := 0
  positions := 0
  X := X
  W := W
  back := back
  disks := disks
  pos := pos
  incident := by
    intro hn
    exact (hn ⟨pt,by
      have eq : ContinuousMap.id stage.carrier = ContinuousMap.const _ pt :=
        ContinuousMap.ext fun _ => Subsingleton.elim _ _
      rw [eq]⟩).elim
  vc := Nat.card_unique
  ec := Nat.card_of_isEmpty
  fc := by rw [Nat.card_of_isEmpty]; simp
  tv := Nat.card_unique
  te := Nat.card_of_isEmpty
  tj := Nat.card_of_isEmpty

def source : Model.SourceData model.{u} where
  edge := Equiv.equivOfIsEmpty (Fin 0) (RelCWComplex.cell stage.carrier 1)
  vertex _ := pt
  label := Fin.elim0
  starts a := Fin.elim0 a.1
  reads a := Fin.elim0 a.1
  incidence := by intro _ e; exact Fin.elim0 e

def target : Model.TargetData model.{u} where
  positions := positions
  owner j := Fin.elim0 j
  unique j := Fin.elim0 j
  disks := attachment stage.carrier
  marking := marking (Y := stage.carrier) pt
  trace j := Fin.elim0 j
  ambient := ambient_empty

def polygon : Model.Polygon model.{u} where
  src := source
  tgt := target
  face := Equiv.equivOfIsEmpty (Σ j : Fin 0, Fin (X.k j)) (RelCWComplex.cell stage.carrier 2)
  signed i := Fin.elim0 i
  maps j := Fin.elim0 j.1
  order j := Fin.elim0 j
  bottom j := Fin.elim0 j
  sides j := Fin.elim0 j.1

theorem normalize {A B : Stage.{u}} (hc : ConnectedSpace A.carrier)
    {f : C(A.carrier,B.carrier)} (hf : f.Nullhomotopic) :
    ∃ m : Model.{u}, m.Marked ∧ m.NormalForm A B f := by
  obtain ⟨b,hb⟩ := hf
  let a := Classical.arbitrary A.carrier
  let p := ContinuousMap.const A.carrier pt.{u}
  let s := ContinuousMap.const stage.carrier a
  have eq : p.comp s = ContinuousMap.id _ :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  exact ⟨model,⟨polygon⟩,p,ContinuousMap.const _ b,
    .retract p s (by rw [eq]) hc connected,hb⟩

end WhiteheadDirect.EmptyDiagram
