import WhiteheadDirect.ReattachTargetData

/-!
# The one-skeleton of the CW structure induced by a marking

The ambient rose need not have been marked in its original CW structure.
Use the structure reconstructed from the bouquet, and identify its
one-skeleton with the original lower space by the identity on points.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover (diskCenter)
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.TargetData
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (T : TargetData m)

def markedStage : Stage.{u} where
  ambient := m.tgt.carrier
  carrier := univ
  cw := Rose.Charts.cw T.marking
  dim := Rose.Charts.no_cells (J := Fin m.faces) (L := Fin m.letters)

theorem markedFinite : CWComplex.Finite T.markedStage.carrier :=
  T.marking.finiteCW

open Rose.Charts

theorem markedVertex : Nat.card (RelCWComplex.cell T.markedStage.carrier 0) = 1 := by
  letI : Unique (Cell.{u} (Fin m.faces) (Fin m.letters) 0) :=
    { default := .point
      uniq := by intro c; cases c; rfl }
  exact Nat.card_unique (α := Cell.{u} (Fin m.faces) (Fin m.letters) 0)

def markedEdges : Fin m.letters ≃ RelCWComplex.cell T.markedStage.carrier 1 where
  toFun := Cell.edge
  invFun := by
    intro i
    change Cell.{u} (Fin m.faces) (Fin m.letters) 1 at i
    cases i with | edge l => exact l
  left_inv _ := rfl
  right_inv := by
    intro i
    change Cell.{u} (Fin m.faces) (Fin m.letters) 1 at i
    cases i
    rfl

def markedFaces : Fin m.faces ≃ RelCWComplex.cell T.markedStage.carrier 2 where
  toFun := Cell.face
  invFun := by
    intro i
    change Cell.{u} (Fin m.faces) (Fin m.letters) 2 at i
    cases i with | face j => exact j
  left_inv _ := rfl
  right_inv := by
    intro i
    change Cell.{u} (Fin m.faces) (Fin m.letters) 2 at i
    cases i
    rfl

private theorem markedPoint (v : EdgeMap.vertex T.markedStage.carrier) :
    (EdgeMap.point v).val.val = T.marking.pt.val := by
  let z := diskCenter 0
  refine (RetainedCW.internal_value T.markedStage 0 v z.val (mem_univ _)).trans ?_
  change total T.marking v z.val = _
  rw [total_apply T.marking v _ z.property]
  change Cell.{u} (Fin m.faces) (Fin m.letters) 0 at v
  cases v
  rfl

private theorem markedPath (i : Fin m.letters) (t : I) :
    (EdgeMap.path (X := T.markedStage.carrier) (T.markedEdges i) t).val.val =
      (T.marking.b.edge i t).val := by
  let z := TwoSphere.pack (fun _ : Fin 1 => t)
  refine (RetainedCW.internal_value T.markedStage 1 (T.markedEdges i) z.val (mem_univ _)).trans ?_
  change total T.marking (Cell.edge i) z.val = _
  rw [total_apply T.marking _ _ z.property]
  exact congrArg (fun s => (T.marking.b.edge i s).val)
    (congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0)

private theorem marked_mem (x : T.disks.lower) :
    (⟨x.val,mem_univ _⟩ : T.markedStage.carrier) ∈ EdgeMap.graph T.markedStage.carrier := by
  obtain ⟨p,hp⟩ := T.marking.b.quotient.surjective x
  rcases p with _|⟨i,t⟩
  · let v : EdgeMap.vertex T.markedStage.carrier := Cell.point
    have hh : (⟨x.val,mem_univ _⟩ : T.markedStage.carrier) = (EdgeMap.point v).val :=
      Subtype.ext ((T.markedPoint v).trans (congrArg Subtype.val hp)).symm
    rw [hh]
    exact Subtype.property _
  · have hh : (⟨x.val,mem_univ _⟩ : T.markedStage.carrier) =
        (EdgeMap.path (X := T.markedStage.carrier) (T.markedEdges i) t).val :=
      Subtype.ext ((T.markedPath i t).trans (congrArg Subtype.val hp)).symm
    rw [hh]
    exact Subtype.property _

def markedMap : C(T.disks.lower,EdgeMap.graph T.markedStage.carrier) := by
  refine ⟨fun x => ⟨_,T.marked_mem x⟩,?_⟩
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_subtype_val

theorem markedBijective : Function.Bijective T.markedMap := by
  constructor
  · intro x y he
    exact Subtype.ext (congrArg (fun z : EdgeMap.graph T.markedStage.carrier => z.val.val) he)
  · intro y
    rcases EdgeMap.cover y with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · exact ⟨T.marking.pt,Subtype.ext (Subtype.ext (T.markedPoint v).symm)⟩
    · obtain ⟨i,rfl⟩ := T.markedEdges.surjective e
      exact ⟨T.marking.b.edge i t,Subtype.ext (Subtype.ext (T.markedPath i t).symm)⟩

def markedHomeo : T.disks.lower ≃ₜ EdgeMap.graph T.markedStage.carrier := by
  letI : CompactSpace T.disks.lower := T.marking.b.quotient.surjective.compactSpace
    T.marking.b.quotient.continuous
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ T.markedBijective)
    T.markedMap.continuous

end WhiteheadDirect.Model.TargetData
