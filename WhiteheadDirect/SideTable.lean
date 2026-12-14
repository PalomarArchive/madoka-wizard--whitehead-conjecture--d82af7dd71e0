import WhiteheadDirect.PullWalk
import WhiteheadDirect.SideIndices
import WhiteheadDirect.SideReading
import WhiteheadDirect.BridgeProfile

/-!
# Restricting the lift tables to a connected subcomplex

Retain a word precisely when one of its disks survives, and use only
the copy indices corresponding to retained disks. Every edge in their
boundary is in the subcomplex, with its original orientation.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.SideIndices
universe u
attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m}
    {A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier)} (C : P.SideIndices A)

def graph : GraphIndex (m.sideStage A) (Fin C.v) (Fin C.e) := ⟨C.vert,C.edgeEquiv⟩
def posIndex (q : Fin C.r) := (C.position q).val
def owner (q : Fin C.r) : Fin C.j :=
  C.face.symm ⟨m.X.owner (C.posIndex q),(P.sideF_mem A _).mpr (C.position q).property⟩
def old (j : Fin C.j) := P.tgt.positions (C.face j).val

theorem owner_eq (q : Fin C.r) :
    (C.face (C.owner q)).val = m.X.owner (C.posIndex q) :=
  congrArg Subtype.val (C.face.apply_symm_apply _)

theorem mem (j : Fin C.j) (p : Fin m.positions) :
    p ∈ C.old j ↔ ∃ q, C.posIndex q = p ∧ C.owner q = j := by
  rw [old,P.tgt.owner]
  constructor
  · intro ho
    have pos := (P.sideF_mem A _).mp (C.face j).property
    obtain ⟨q,eq⟩ := C.position.surjective ⟨p,ho.symm ▸ pos⟩
    have e : C.posIndex q = p := congrArg Subtype.val eq
    exact ⟨q,e,C.face.injective (Subtype.ext ((C.owner_eq q).trans
      ((congrArg m.X.owner e).trans ho)))⟩
  · rintro ⟨q,rfl,rfl⟩
    exact (C.owner_eq q).symm

theorem nonempty_word (j : Fin C.j) : C.old j ≠ [] := by
  obtain ⟨p,hp⟩ := m.W.nonempty (C.face j).val
  exact List.ne_nil_of_mem ((P.tgt.owner _ p).mpr hp)

def lists : OccurrenceList C.posIndex C.owner C.old :=
  Classical.choice (OccurrenceList.exists_list _ _ _
    (fun _ _ he => C.position.injective (Subtype.ext he)) C.mem
    (fun j => P.tgt.unique (C.face j).val) C.nonempty_word)

theorem walk_val (a : Fin C.e × Bool) (t : I) :
    (C.graph.walk a t).val = m.walk P.src.edge ((C.edge a.1).val,a.2) t :=
  m.sideOriented A (C.edgeEquiv a.1) a.2 t

def table : PullWalk m (m.sideStage A) (Fin C.v) (Fin C.e) (Fin C.d) (Fin C.b)
    (Fin C.j) (Fin C.r) where
  graph := C.graph
  dir := C.dir
  letter a := (C.letter a).val
  edge e := (C.edge e).val
  position := C.posIndex
  owner := C.owner
  k := C.k
  pos := C.pos
  copy j k := (C.copy j k).val.val
  old := C.old
  lists := C.lists
  inj := fun _ _ he => C.letter.injective (Subtype.ext he)
  hit a := by
    have hm := P.side_letter A ((C.edge a.1).val,a.2) (C.edge a.1).property
    obtain ⟨i,hi⟩ := C.letter.surjective ⟨_,hm⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  bound p t := by
    rw [← C.owner_eq]
    exact (C.copy (C.owner p) t).val.isLt
  lift p t := by
    have hm := P.side_lift A _ _ (C.copy (C.owner p) t).property (C.posIndex p)
      (C.owner_eq p).symm
    obtain ⟨e,he⟩ := C.edge.surjective ⟨_,hm⟩
    exact ⟨e,congrArg Subtype.val he⟩
  path j i s := chart (m.sideStage A) (C.faceEquiv ⟨j,i⟩) (Rose.square s 0)
  closed j i := by
    apply Subtype.ext
    erw [m.sideChart,m.sideChart,C.faceEquiv_val]
    exact P.sides _ 1 0 (.inr (.inl rfl))
  follows j i p u v word t s time a eq := by
    apply Subtype.ext
    erw [m.sideChart,C.faceEquiv_val,C.walk_val,eq]
    exact P.bottom (C.face j).val (C.copy j i).val p u v word t s time

variable (ess : m.Essential) (ca : ConnectedSpace A)
    (res : ¬ (m.f.comp (incl (A : Set m.src.carrier))).Nullhomotopic)

def model : Model.{u} where
  src := m.sideStage A
  tgt := P.tgt.sideStage _ _ (P.side_support A)
  sf := m.sideFinite A
  tf := P.tgt.sideFinite _ _ (P.side_support A)
  sc := ca
  f := P.sideMap A ess
  onto := P.side_surjective A ess ca
  dirs := C.d
  letters := C.b
  vertices := C.v
  edges := C.e
  faces := C.j
  positions := C.r
  X := C.table.data.diagram
  W := C.table.data.words
  back := C.table.data.back
  disks := C.table.data.disks
  pos := C.pos
  incident _ := C.graph.onto (m.sideFinite A) ca (Classical.choice (C.nonempty res))
  vc := (Nat.card_congr C.vert.symm).trans (Nat.card_fin _)
  ec := (Nat.card_congr C.edgeEquiv.symm).trans (Nat.card_fin _)
  fc := by
    rw [← Nat.card_congr C.faceEquiv,Nat.card_sigma]
    simp only [Nat.card_fin]
    rfl
  tv := P.tgt.sideVertex _ _ (P.side_support A)
  te := (Nat.card_congr (C.letter.trans (P.tgt.sideEdges _ _ (P.side_support A))).symm).trans
    (Nat.card_fin _)
  tj := (Nat.card_congr (C.face.trans (P.tgt.sideFaces _ _ (P.side_support A))).symm).trans
    (Nat.card_fin _)

def reindex : P.Reindex A (C.model ess ca res) where
  edges := C.edgeEquiv
  letters := ⟨fun a => (C.letter a).val,fun _ _ he => C.letter.injective (Subtype.ext he)⟩
  positions := C.position
  labels := C.table.letters
  multiplicity p := congrArg (P.copies A) (C.owner_eq p)

end WhiteheadDirect.Model.Polygon.SideIndices
