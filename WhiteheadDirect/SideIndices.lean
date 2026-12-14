import WhiteheadDirect.SideStage
import WhiteheadDirect.SideSupport
import WhiteheadDirect.SideImage

/-!
# Numbering the source and image of a restricted polygonal map

Restrict the edge enumeration and discard the target faces with no
remaining copies. The surviving copies of each face are reindexed
separately. Their disjoint union enumerates precisely the source disks.
-/
open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)
  (A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier))

structure SideIndices where
  v : ℕ
  e : ℕ
  d : ℕ
  b : ℕ
  j : ℕ
  r : ℕ
  vert : Fin v ≃ RelCWComplex.cell (m.sideStage A).carrier 0
  edge : Fin e ≃ {i : Fin m.edges // P.src.edge i ∈ A.I 1}
  dir : Fin d ≃ Fin b × Bool
  letter : Fin b ≃ ↥(P.sideL A)
  face : Fin j ≃ ↥(P.sideF A)
  position : Fin r ≃ {p : Fin m.positions // 0 < P.copies A (m.X.owner p)}

theorem sideIndices : Nonempty (P.SideIndices A) := by
  let B := Nat.card (P.sideL A)
  let E := {i : Fin m.edges // P.src.edge i ∈ A.I 1}
  let R := {p : Fin m.positions // 0 < P.copies A (m.X.owner p)}
  exact ⟨{
    v := Nat.card (A.I 0)
    e := Nat.card E
    d := Nat.card (Fin B × Bool)
    b := B
    j := Nat.card (P.sideF A)
    r := Nat.card R
    vert := m.sideCells A 0
    edge := (Finite.equivFin E).symm
    dir := (Finite.equivFin (Fin B × Bool)).symm
    letter := (Finite.equivFin ↥(P.sideL A)).symm
    face := (Finite.equivFin ↥(P.sideF A)).symm
    position := (Finite.equivFin R).symm }⟩

namespace SideIndices
variable {P A} (I : P.SideIndices A)

def edgeEquiv : Fin I.e ≃ RelCWComplex.cell (m.sideStage A).carrier 1 :=
  I.edge.trans (P.src.edge.subtypeEquiv (fun _ => Iff.rfl))

@[simp] theorem edgeEquiv_val (a : Fin I.e) :
    (I.edgeEquiv a).val = P.src.edge (I.edge a).val := rfl

def k (a : Fin I.j) := P.copies A (I.face a).val

theorem pos (a : Fin I.j) : 0 < I.k a :=
  (P.sideF_mem A _).mp (I.face a).property

def copy (a : Fin I.j) : Fin (I.k a) ≃
    {i : Fin (m.X.k (I.face a).val) // P.face ⟨(I.face a).val,i⟩ ∈ A.I 2} :=
  (Finite.equivFin {i : Fin (m.X.k (I.face a).val) //
    P.face ⟨(I.face a).val,i⟩ ∈ A.I 2}).symm

private def supportedCopies (P : Polygon m)
    (A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier)) :
    (Σ a : ↥(P.sideF A), {i : Fin (m.X.k a.val) // P.face ⟨a.val,i⟩ ∈ A.I 2}) ≃
      (Σ a : Fin m.faces, {i : Fin (m.X.k a) // P.face ⟨a,i⟩ ∈ A.I 2}) where
  toFun x := ⟨x.1.val,x.2⟩
  invFun x := ⟨⟨x.1,(P.sideF_iff A x.1).mpr ⟨x.2.val,x.2.property⟩⟩,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def faceEquiv : (Σ a : Fin I.j, Fin (I.k a)) ≃ RelCWComplex.cell (m.sideStage A).carrier 2 :=
  (Equiv.sigmaCongr I.face I.copy).trans
    ((supportedCopies P A).trans (P.copiesEquiv A))

@[simp] theorem faceEquiv_val (t : Σ a : Fin I.j, Fin (I.k a)) :
    (I.faceEquiv t).val = P.face ⟨(I.face t.1).val,(I.copy t.1 t.2).val⟩ := rfl
/-- If the restriction is essential then some edge survives. Without
edges there can be no retained faces, and all the remaining vertices
map to the basepoint. Connectedness of the side is not required here. -/
theorem nonempty (ess : ¬ (m.f.comp (incl (A : Set m.src.carrier))).Nullhomotopic) :
    Nonempty (Fin I.e) := by
  by_contra hn
  have essential : m.Essential := fun null => ess (null.comp_left _)
  have constant : m.f.comp (incl (A : Set m.src.carrier)) =
      ContinuousMap.const _ P.tgt.marking.pt.val := by
    apply ContinuousMap.ext
    intro x
    change m.f x.val = P.tgt.marking.pt.val
    obtain ⟨⟨n,i⟩,hi⟩ := Stage.exists_part (A := m.sideStage A) x
    match n with
    | 0 =>
      obtain ⟨z,_,he⟩ := hi
      let v : A.I 0 := i
      have hh : (EdgeMap.point (X := m.src.carrier) v.val).val = x.val :=
        (congrArg (fun w => RelCWComplex.map (C := (univ : Set m.src.carrier)) 0 v.val w)
          (Subsingleton.elim 0 z)).trans he
      rw [← hh]
      exact P.vertex_to_point essential v.val
    | 1 => exact (hn ⟨I.edgeEquiv.symm i⟩).elim
    | 2 =>
      let a := I.faceEquiv.symm i
      let j := (I.face a.1).val
      let k := I.copy a.1 a.2
      obtain ⟨p,hp⟩ := m.W.nonempty j
      exact (hn ⟨I.edge.symm ⟨_,P.side_lift A j k.val k.property p hp⟩⟩).elim
    | k+3 => exact (((m.sideStage A).dim (k+3) (by omega)).false i).elim
  exact ess ⟨_,by rw [constant]⟩

end SideIndices
end WhiteheadDirect.Model.Polygon
