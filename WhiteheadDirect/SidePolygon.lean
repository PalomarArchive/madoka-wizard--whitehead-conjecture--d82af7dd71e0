import WhiteheadDirect.SideTable
import WhiteheadDirect.BoundaryIncidence
import WhiteheadDirect.IntervalTarget

/-!
# Restriction to an essential connected side

The domain is the actual subcomplex and the target its image. No
homotopy change of coordinates is needed. The maps of all lifted disks
and all oriented edge paths are the original maps with restricted range.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m}
    {A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier)}

namespace SideIndices

variable (C : P.SideIndices A) (ess : m.Essential) (ca : ConnectedSpace A)
    (res : ¬ (m.f.comp (incl (A : Set m.src.carrier))).Nullhomotopic)
    (R : P.tgt.SideRoseData _ _ (P.side_support A) C.face C.letter)

theorem maps (j : Σ j : Fin C.j, Fin (C.k j)) (z : Disk 2) :
    (C.model ess ca res).f ((C.model ess ca res).faceAt (C.faceEquiv j) z) =
      R.disks.chart j.1 z := by
  apply Subtype.ext
  change m.f (chart (m.sideStage A) (C.faceEquiv j) z).val = (R.disks.chart j.1 z).val
  erw [m.sideChart,C.faceEquiv_val,R.charts,P.maps]

def label (i : Fin C.d) : C(I,(P.tgt.sideStage _ _ (P.side_support A)).carrier) :=
  if (C.dir i).2 then (incl R.disks.lower).comp (R.b.edge (C.dir i).1).toContinuousMap
  else (incl R.disks.lower).comp (R.b.edge (C.dir i).1).symm.toContinuousMap

theorem signed (i : Fin C.d) (t : I) :
    C.label R i t = (R.b.edge (C.dir i).1 (if (C.dir i).2 then t else unitInterval.symm t)).val := by
  unfold label
  split <;> rfl

theorem reads (a : Fin C.e × Bool) (t : I) :
    P.sideMap A ess (C.graph.walk a t) = C.label R (C.table.label a) t := by
  apply Subtype.ext
  change m.f (C.graph.walk a t).val = (C.label R _ t).val
  rw [C.walk_val,C.signed,R.edges,P.src.reads]
  change P.src.label (m.X.label (C.table.oldEnd a)) t = _
  rw [C.table.labels,P.signed]
  simp only [Alphabet.send,CyclicTowers.Counting.Diagram.letter,Equiv.apply_symm_apply]
  rfl

include ess ca res in
theorem interval (j : Fin C.j) (p : Fin C.r) (u v : List (Fin C.r))
    (word : C.lists.word j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((C.lists.word j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    R.loop j s = R.b.edge (C.dir (C.table.start p)).1
      (if (C.dir (C.table.start p)).2 then t else unitInterval.symm t) := by
  let k := (⟨0,C.pos j⟩ : Fin (C.k j))
  apply Subtype.ext
  rw [← R.bottom]
  have eq : R.disks.chart j (Rose.square s 0) =
      P.sideMap A ess (C.table.path j k s) :=
    (C.maps ess ca res R ⟨j,k⟩ _).symm
  have step : C.table.path j k s = C.graph.walk (C.table.ends p 0) t :=
    C.table.data.follows j k p u v word t s time
  rw [eq,step,C.reads ess R,C.signed]
  rfl

def target : TargetData (C.model ess ca res) :=
  intervalTarget _ C.lists.word C.lists.nodup C.lists.cycle.mem R.disks R.pt R.b R.loop
    R.bottom R.sides (C.interval ess ca res R)
    (P.tgt.sideAmbient _ _ (C.model ess ca res) C.face C.letter _ _ C.lists.map C.table.starts)

theorem sides (j : Σ j : Fin C.j, Fin (C.k j)) (s t : I) (hs : s = 0 ∨ s = 1 ∨ t = 1) :
    (C.model ess ca res).faceAt (C.faceEquiv j) (Rose.square s t) =
      (C.model ess ca res).faceAt (C.faceEquiv j) (Rose.square 0 0) := by
  apply Subtype.ext
  change (chart (m.sideStage A) (C.faceEquiv j) _).val =
    (chart (m.sideStage A) (C.faceEquiv j) _).val
  erw [m.sideChart,m.sideChart,C.faceEquiv_val]
  exact P.sides _ s t hs

def source : SourceData (C.model ess ca res) where
  edge := C.edgeEquiv
  vertex := C.graph.point
  label := C.label R
  starts := C.graph.starts
  reads := C.reads ess R
  incidence := boundary_incidence (C.target ess ca res R) C.edgeEquiv C.faceEquiv
    C.table.data.follows (C.sides ess ca res)

def polygon : Polygon (C.model ess ca res) where
  src := C.source ess ca res R
  tgt := C.target ess ca res R
  face := C.faceEquiv
  signed := C.signed R
  maps := C.maps ess ca res R
  order := C.lists.cycle.order
  bottom := C.table.data.follows
  sides := C.sides ess ca res

end SideIndices

theorem restrict (P : Polygon m) (ess : m.Essential)
    (A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier)) (ca : ConnectedSpace A) :
    P.Restriction A := by
  intro res
  obtain ⟨C⟩ := P.sideIndices A
  obtain ⟨R⟩ := P.tgt.sideRose _ _ (P.side_support A) C.face C.letter
  exact ⟨C.model ess ca res,ContinuousMap.HomotopyEquiv.refl _,incl _,
    ⟨C.polygon ess ca res R⟩,⟨C.reindex ess ca res⟩,.refl _⟩

end WhiteheadDirect.Model.Polygon
