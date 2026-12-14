import WhiteheadDirect.CancelRim
import WhiteheadDirect.CancelIndex

/-!
# Numbering the two reattachments

The source morphism on the graph is unchanged under the two graph
homeomorphisms. Together with the positive number of copies of each
disk this proves surjectivity on the entire target.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m} {T : Turn m} {D : ∀ j, P.Track T j}
    {A : Reattachment m.src (srcRim D)} {B : P.tgt.NewTarget (tgtRim D)}

structure CancelMap {m : Model.{u}} {P : Polygon m} {T : Turn m} {D : ∀ j, P.Track T j}
    (A : Reattachment m.src (srcRim D)) (B : P.tgt.NewTarget (tgtRim D)) where
  g : C(A.stage.carrier,B.stage.carrier)
  sc : ConnectedSpace A.stage.carrier
  low : ∀ x : EdgeMap.graph m.src.carrier, g (A.base x).val = (B.base (P.graphMap x)).val
  disk : ∀ i z, g (A.disks.chart i z) = B.disks.chart (P.face.symm i).1 z
  vert : Fin m.vertices ≃ RelCWComplex.cell A.stage.carrier 0

namespace CancelMap
variable (M : CancelMap A B) (C : P.CancelIndex T)

theorem onto : Function.Surjective M.g := by
  intro y
  obtain ⟨x|⟨j,z⟩,rfl⟩ := B.disks.quotient.surjective y
  · obtain ⟨b,rfl⟩ := B.base.surjective x
    obtain ⟨a,rfl⟩ := P.graphMap_onto b
    exact ⟨_,M.low a⟩
  · let i := P.face ⟨j,⟨0,m.pos j⟩⟩
    exact ⟨A.disks.chart i z,by rw [M.disk]; simp only [i,Equiv.symm_apply_apply]; rfl⟩

def graph : GraphIndex A.stage (Fin m.vertices) (Fin m.edges) :=
  ⟨M.vert,P.src.edge.trans A.edges⟩

def face : (Σ j : Fin m.faces, Fin (m.X.k j)) ≃ RelCWComplex.cell A.stage.carrier 2 :=
  P.face.trans A.faces

def path (j : Fin m.faces) (k : Fin (m.X.k j)) (s : I) :=
  chart A.stage (face (A := A) ⟨j,k⟩) (Rose.square s 0)

def walkPoint (P : Polygon m) (a : m.End) (t : I) : EdgeMap.graph m.src.carrier :=
  EdgeMap.path (X := m.src.carrier) (P.src.edge a.1) (if a.2 then t else unitInterval.symm t)

theorem walk_old (P : Polygon m) (a : m.End) (t : I) :
    (walkPoint P a t).val = m.walk P.src.edge a t := by
  rcases a with ⟨i,_|_⟩ <;> rfl

theorem walk (a : m.End) (t : I) :
    M.graph.walk a t = (A.base (walkPoint P a t)).val := by
  rcases a with ⟨i,_|_⟩
  · exact A.path _ (unitInterval.symm t)
  · exact A.path _ t

theorem path_eq (A : Reattachment m.src (srcRim D)) (j : Fin m.faces)
    (k : Fin (m.X.k j)) (s : I) :
    path (A := A) j k s = (A.base (srcH D (P.face ⟨j,k⟩) (1,s))).val := by
  let z : Period.S := ⟨_,rimSlide_mem s 0 (.inr (.inr (.inr rfl)))⟩
  have eq := A.attach (P.face ⟨j,k⟩) z
  unfold srcRim at eq
  rw [newRim_bottom _ _ _ s z rfl] at eq
  unfold path face
  rw [Equiv.trans_apply,A.chart]
  exact congrArg Subtype.val eq

theorem sides (A : Reattachment m.src (srcRim D)) (j : Σ j : Fin m.faces, Fin (m.X.k j))
    (s r : I) (h : s = 0 ∨ s = 1 ∨ r = 1) :
    chart A.stage (face (A := A) j) (Rose.square s r) =
    chart A.stage (face (A := A) j) (Rose.square 0 0) := by
  let z : Period.S := ⟨_,rimSlide_mem s r (by tauto)⟩
  have eq := A.attach (P.face j) z
  unfold srcRim at eq
  rw [newRim_sides _ _ _ s r z rfl h] at eq
  refine Eq.trans ?_ (path_eq A j.1 j.2 0).symm
  unfold face
  rw [Equiv.trans_apply,A.chart]
  exact congrArg Subtype.val eq

def table := C.table A.stage M.graph (path (A := A))
  (fun j k => sides A ⟨j,k⟩ 1 0 (.inr (.inl rfl))) (by
    intro j k a u v word t s time
    rw [path_eq,M.walk]
    apply congrArg (fun x => (A.base x).val)
    apply Subtype.ext
    rw [srcH_val,walk_old,(D j).finish k a u v word t s time])

def model : Model.{u} where
  src := A.stage
  tgt := B.stage
  sf := A.finite
  tf := B.finite
  sc := M.sc
  f := M.g
  onto := M.onto
  dirs := m.dirs
  letters := m.letters
  vertices := m.vertices
  edges := m.edges
  faces := m.faces
  positions := C.r
  X := (M.table C).diagram
  W := (M.table C).words
  back := (M.table C).back
  disks := (M.table C).disks
  pos := m.pos
  incident _ := M.graph.onto A.finite M.sc (m.disks.endAt T.p 0).1
  vc := (Nat.card_congr A.vertices.symm).trans m.vc
  ec := (Nat.card_congr A.edges.symm).trans m.ec
  fc := (Nat.card_congr A.faces.symm).trans m.fc
  tv := B.tv
  te := B.te
  tj := B.tj

def counts : CancelCounts m (M.model C) {T.p,m.W.next T.p} where
  relabel := Function.Embedding.refl _
  position := C.pos
  reads _ := rfl
  copies _ := rfl

end CancelMap
end WhiteheadDirect.Model.Polygon
