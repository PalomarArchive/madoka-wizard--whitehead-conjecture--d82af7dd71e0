import WhiteheadDirect.BridgeSize

/-!
# Counting the lifted disks retained on a side of a bridge

The face marking numbers the copies over each target face. Restricting
it to a subcomplex determines all the new multiplicities and their sum.
Their bounds and the strict drop in the number of source edges need no
assumptions on the construction of the restricted target.
-/

open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)
  (A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier))

/-- Multiplicity after retaining precisely the source disks in the side. -/
def copies (j : Fin m.faces) : ℕ :=
  Nat.card {i : Fin (m.X.k j) // P.face ⟨j,i⟩ ∈ A.I 2}

theorem copies_le (j : Fin m.faces) : P.copies A j ≤ m.X.k j := by
  classical
  unfold copies
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le

/-- Reading a retained disk as a pair consisting of its target face
and its copy index is a bijection. -/
def copiesEquiv :
    (Σ j : Fin m.faces, {i : Fin (m.X.k j) // P.face ⟨j,i⟩ ∈ A.I 2}) ≃
      RelCWComplex.cell (A : Set m.src.carrier) 2 where
  toFun t := ⟨P.face ⟨t.1,t.2.val⟩,t.2.property⟩
  invFun t := ⟨(P.face.symm t.val).1,⟨(P.face.symm t.val).2,by
    change P.face (P.face.symm t.val) ∈ A.I 2
    rw [P.face.apply_symm_apply]
    exact t.property⟩⟩
  left_inv := by
    rintro ⟨j,⟨i,hi⟩⟩
    let pack : {x : Σ j : Fin m.faces, Fin (m.X.k j) // P.face x ∈ A.I 2} →
        (Σ j : Fin m.faces, {i : Fin (m.X.k j) // P.face ⟨j,i⟩ ∈ A.I 2}) :=
      fun x => ⟨x.val.1,⟨x.val.2,x.property⟩⟩
    have h : P.face (P.face.symm (P.face ⟨j,i⟩)) ∈ A.I 2 := by
      rw [P.face.apply_symm_apply]
      exact hi
    exact congrArg pack (show (⟨P.face.symm (P.face ⟨j,i⟩),h⟩ :
      {x // P.face x ∈ A.I 2}) = ⟨⟨j,i⟩,hi⟩ from Subtype.ext (P.face.symm_apply_apply _))
  right_inv := by
    intro t
    exact Subtype.ext (P.face.apply_symm_apply t.val)

theorem copies_sum :
    ∑ j, P.copies A j = Nat.card (RelCWComplex.cell (A : Set m.src.carrier) 2) := by
  classical
  rw [← Nat.card_congr (P.copiesEquiv A)]
  simp only [copies,Nat.card_eq_fintype_card,Fintype.card_sigma]

/-- Every face in a model has a nonempty word. Hence a vanishing level
of the profile bounds all the multiplicities in that model. -/
theorem height_le_of_profile {n : Model.{u}}
    (eq : n.complexity = bridgeProfile m.X (P.copies A)) : n.height ≤ m.height := by
  apply Finset.sup_le
  intro j _
  by_contra! h
  let d := n.X.k j
  have none (i : Fin m.faces) : ¬ d ≤ P.copies A i :=
    not_le.mpr (((P.copies_le A i).trans (m.bound i)).trans_lt h)
  have zero : (n.complexity d).1 = 0 := by
    rw [eq]
    simp [bridgeProfile,countProfile,none]
  obtain ⟨p,hp⟩ := n.W.nonempty j
  let a := n.X.letter (n.W.start p)
  have pos : 0 < (n.X.positions a d).card :=
    Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr
      ⟨(n.W.occurs a p).mpr rfl,by rw [hp]⟩⟩
  have total : (n.X.positions a d).card ≤ (n.complexity d).1 :=
    Finset.single_le_sum (f := fun b => (n.X.positions b d).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact (pos.trans_le total).ne zero.symm

/-- Only the realization of the restriction remains to be constructed.
The subcomplex determines the edge count and the entire profile. -/
def Side : Prop :=
  ¬ (m.f.comp (incl (A : Set m.src.carrier))).Nullhomotopic →
    ∃ (n : Model.{u}) (e : ContinuousMap.HomotopyEquiv A n.src.carrier)
      (r : C(n.tgt.carrier,m.tgt.carrier)),
      Marked n ∧ n.edges = Nat.card (RelCWComplex.cell (A : Set m.src.carrier) 1) ∧
      n.complexity = bridgeProfile m.X (P.copies A) ∧
      (m.f.comp (incl (A : Set m.src.carrier))).Homotopic (r.comp (n.f.comp e.toFun))

theorem piece (build : P.Side A)
    (lt : Nat.card (RelCWComplex.cell (A : Set m.src.carrier) 1) <
      Nat.card (EdgeMap.edge m.src.carrier)) : Piece Marked m A := by
  intro ess
  obtain ⟨n,e,r,mk,ec,eq,comm⟩ := build ess
  exact ⟨n,P.copies A,e,r,mk,P.height_le_of_profile A eq,P.copies_le A,
    ec.trans_lt (lt.trans_eq m.ec),eq,comm⟩

/-- It suffices to realize the two actual sides, in either orientation. -/
theorem afterCut_of_sides (j : Fin m.edges)
    (build : ∀ A B : CWComplex.Subcomplex (Set.univ : Set m.src.carrier),
      BridgeArc A B ((incl (EdgeMap.graph m.src.carrier)).comp
        (EdgeMap.path (X := m.src.carrier) (P.src.edge j))) →
      ConnectedSpace A → ConnectedSpace B → P.src.edge j ∉ A.I 1 → P.src.edge j ∉ B.I 1 →
      P.Side A ∧ P.Side B) : P.src.AfterCut Marked j := by
  letI : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  letI := m.sc
  intro A B h
  obtain ⟨ca,cb⟩ := bridge_connected h
  obtain ⟨ea,eb⟩ := bridge_omitted h
  obtain ⟨la,lb⟩ := bridge_size h
  obtain ⟨sa,sb⟩ := build A B h ca cb ea eb
  exact ⟨P.piece A sa la,P.piece B sb lb⟩

theorem afterCut (j : Fin m.edges)
    (build : ∀ A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier),
      ConnectedSpace A → P.src.edge j ∉ A.I 1 → P.Side A) :
    P.src.AfterCut Marked j :=
  P.afterCut_of_sides j (fun A B _ ca cb ea eb => ⟨build A ca ea,build B cb eb⟩)

end WhiteheadDirect.Model.Polygon
