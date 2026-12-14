import WhiteheadDirect.ShortCW
import WhiteheadDirect.DeleteCounts

/-!
# Numbering the reparametrized cellular map

The inputs at this point concern the incidence diagram and its marking.
There is no choice of the underlying spaces, characteristic squares,
map, quotient projections, profile or height left to make.
-/
open Set Topology CyclicTowers.Topology CyclicTowers.Counting
open OAI.EilenbergGanea.CWCover
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Shortened
universe u

variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} (S : P.Shortened F L h)

/-- The finite diagram to be read from the surviving cells. -/
structure Numbering where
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
  vert : Fin vertices ≃ RelCWComplex.cell S.src.carrier 0
  edge : Fin edges ≃ {e : Fin m.edges // m.X.letter (m.X.label (e,true)) ∉ L}
  face : Fin faces ≃ {j : Fin m.faces // j ∉ F}
  letter : Fin letters ≃ {a : Fin m.letters // a ∉ L}
  position : Fin positions ≃ {p : Fin m.positions //
    m.X.owner p ∉ F ∧ m.X.letter (m.W.start p) ∉ L}
  label : ∀ p, (letter (X.letter (W.start p))).val =
    m.X.letter (m.W.start (position p).val)
  owner : ∀ p, (face (X.owner p)).val = m.X.owner (position p).val
  copies : ∀ j, X.k j = m.X.k (face j).val
  incident : ¬ S.map.Nullhomotopic → Function.Surjective X.vertex

namespace Numbering
variable {S} (N : S.Numbering)

private def pairEquiv (m : Model) (F : Finset (Fin m.faces)) :
    (Σ j : {i : Fin m.faces // i ∉ F}, Fin (m.X.k j.val)) ≃
      {j : (Σ j : Fin m.faces, Fin (m.X.k j)) // j.1 ∉ F} where
  toFun j := ⟨⟨j.1.val,j.2⟩,j.1.property⟩
  invFun j := ⟨⟨j.val.1,j.property⟩,j.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def faceEquiv : (Σ j : Fin N.faces, Fin (N.X.k j)) ≃ RelCWComplex.cell S.src.carrier 2 :=
  (Equiv.sigmaCongr N.face (fun j => finCongr (N.copies j))).trans
    ((pairEquiv m F).trans (P.newDisks F L h))

def model : Model.{u} where
  src := S.src
  tgt := S.tgt
  sf := S.sf
  tf := S.tf
  sc := S.connected
  f := S.map
  onto := S.onto
  dirs := N.dirs
  letters := N.letters
  vertices := N.vertices
  edges := N.edges
  faces := N.faces
  positions := N.positions
  X := N.X
  W := N.W
  back := N.back
  disks := N.disks
  pos j := (m.pos _).trans_eq (N.copies j).symm
  incident := N.incident
  vc := (Nat.card_congr N.vert.symm).trans (Nat.card_fin _)
  ec := (Nat.card_congr (N.edge.trans (P.newEdges F L h)).symm).trans (Nat.card_fin _)
  fc := by
    rw [← Nat.card_congr N.faceEquiv,Nat.card_sigma]
    simp only [Nat.card_fin]
  tv := P.vertex_count F L h
  te := (Nat.card_congr (N.letter.trans (P.newLetters F L h)).symm).trans (Nat.card_fin _)
  tj := (Nat.card_congr (N.face.trans (P.newFaces F L h)).symm).trans (Nat.card_fin _)

def reindex : DeleteReindex m N.model F L where
  letters := N.letter
  positions := N.position
  label := N.label
  multiplicity p := (N.copies (N.X.owner p)).trans (congrArg m.X.k (N.owner p))

theorem maps (j : Σ j : Fin N.faces, Fin (N.X.k j)) (z : Disk 2) :
    N.model.f (N.model.faceAt (N.faceEquiv j) z) =
      chart S.tgt (P.newFaces F L h (N.face j.1)) z :=
  S.maps ⟨(N.face j.1).val,finCongr (N.copies j.1) j.2⟩ (N.face j.1).property z

theorem rechart : P.Rechart F L h N.model :=
  ⟨S.sourceHomeo,S.targetHomeo,fun x => (S.commutes x).symm⟩

theorem component : ComponentModel m N.model (P.tgt.closed F L h) :=
  P.component F L h N.rechart

end Numbering
end WhiteheadDirect.Model.Polygon.Shortened
