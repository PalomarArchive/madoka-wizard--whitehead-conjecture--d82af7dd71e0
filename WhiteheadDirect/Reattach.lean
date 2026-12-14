import WhiteheadDirect.ReattachCW

/-!
# Reattachment along prescribed circles

The quotient charts induce the required CW structure. The attachment
used here is the one read back from that structure. The inclusion of
the original graph is a homeomorphism onto its actual one-skeleton.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

namespace Reattachment.Realization

variable {A : Stage.{u}}
  {r : RelCWComplex.cell A.carrier 2 → C(Period.S,EdgeMap.graph A.carrier)}
  (R : Realization r) (hf : CWComplex.Finite A.carrier)

theorem vertex_image (v : EdgeMap.vertex A.carrier) :
    (EdgeMap.point (X := (R.stage hf).carrier) v).val = R.homeo hf (R.incl (EdgeMap.point v)) :=
  R.map_stage hf 0 v (diskCenter 0)

theorem path_image (e : EdgeMap.edge A.carrier) (t : I) :
    (EdgeMap.path (X := (R.stage hf).carrier) e t).val =
      R.homeo hf (R.incl (EdgeMap.path e t)) :=
  R.map_stage hf 1 e (TwoSphere.pack (fun _ : Fin 1 => t))

theorem image_mem (g : EdgeMap.graph A.carrier) :
    R.homeo hf (R.incl g) ∈ EdgeMap.graph (R.stage hf).carrier := by
  rcases EdgeMap.cover g with ⟨v,rfl⟩|⟨e,t,rfl⟩
  · rw [← R.vertex_image hf]
    exact Subtype.property _
  · rw [← R.path_image hf]
    exact Subtype.property _

def graphMap (hf : CWComplex.Finite A.carrier) :
    C(EdgeMap.graph A.carrier,EdgeMap.graph (R.stage hf).carrier) :=
  ⟨fun g => ⟨_,R.image_mem hf g⟩,
    ((R.homeo hf).continuous.comp R.incl.continuous).subtype_mk _⟩

theorem graph_bijective : Function.Bijective (R.graphMap hf) := by
  constructor
  · intro g h he
    exact R.injective ((R.homeo hf).injective (congrArg Subtype.val he))
  · intro x
    rcases EdgeMap.cover x with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · exact ⟨EdgeMap.point (X := A.carrier) v,Subtype.ext (R.vertex_image hf v).symm⟩
    · exact ⟨EdgeMap.path (X := A.carrier) e t,Subtype.ext (R.path_image hf e t).symm⟩

def data [CompactSpace (EdgeMap.graph A.carrier)] (hf : CWComplex.Finite A.carrier) :
    Reattachment A r := by
  let d := actualAttachment (X := (R.stage hf).carrier) 2 (R.stage hf).dim
  let b := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (R.graph_bijective hf)) (R.graphMap hf).continuous
  refine
    { stage := R.stage hf
      finite := R.finiteStage hf
      disks := d
      base := b
      vertices := Equiv.refl _
      edges := Equiv.refl _
      faces := Equiv.refl _
      attach := ?_
      point := R.vertex_image hf
      path := R.path_image hf
      chart := fun _ _ => rfl }
  intro j s
  apply Subtype.ext
  exact (R.map_stage hf 2 j (CyclicTowers.DiskHEP.boundaryInclusion 2 s)).trans
    (congrArg (R.homeo hf) (R.boundary j s))

end Reattachment.Realization

theorem reattach (A : Stage.{u}) (hf : CWComplex.Finite A.carrier)
    (r : RelCWComplex.cell A.carrier 2 → C(Period.S,EdgeMap.graph A.carrier)) :
    Nonempty (Reattachment A r) := by
  letI : CWComplex.Finite A.carrier := hf
  letI : CompactSpace A.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  letI : CompactSpace (EdgeMap.graph A.carrier) :=
    isCompact_iff_compactSpace.mp (actualAttachment (X := A.carrier) 2 A.dim).closed_lower.isCompact
  letI : Finite (RelCWComplex.cell A.carrier 2) := hf.finite_cell 2
  exact ⟨(Reattachment.Gluing.realize r).data hf⟩

end WhiteheadDirect
