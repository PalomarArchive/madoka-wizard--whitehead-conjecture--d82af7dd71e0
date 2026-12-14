module

public import IdentitySystem.Planar
public import OAI.GroupTheory.Kervaire.BoundaryFlow

/-! Face weights are measured in turns, as in `scalarRotation`. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open OAI.KervaireFlow
open scoped Classical

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V)

abbrev Faces := Quotient (orbit C.ribbon.face)

abbrev faceOf (d : D) : C.Faces := Quotient.mk _ d

theorem faceOf_step (d : D) : C.faceOf (C.ribbon.σ (C.ribbon.θ d)) = C.faceOf d :=
  (Quotient.sound (s := orbit C.ribbon.face) (Relation.EqvGen.rel d _ rfl)).symm

variable [Fintype D]

/-- The quotient by the face permutation is connected by dual band steps. -/
theorem dualConnected (hc : C.ribbon.Connected) :
    ∀ x y, Relation.ReflTransGen (Adj C.faceOf C.ribbon.θ) x y := by
  apply dual_connected C.faceOf (fun z => ⟨z.out, z.out_eq⟩)
    C.ribbon.σ C.ribbon.θ C.ribbon.involutive C.faceOf_step
  intro d e
  apply OAI.KervaireRibbon.reachable_of_component
  rw [C.ribbon.connected_iff.mp hc]
  trivial

/-- Any zero-sum prescription is obtained from opposite weights on each band. -/
theorem exists_faceFlow (hc : C.ribbon.Connected) (root : C.Faces)
    (η : C.Faces → ℝ) (hη : ∑ z, η z = 0) :
    ∃ γ : D → ℝ, (∀ d, γ (C.ribbon.θ d) = -γ d) ∧
      ∀ z, (∑ d, if C.faceOf d = z then γ d else 0) = η z := by
  obtain ⟨γ,hγ,hd⟩ :=
    exists_flow C.faceOf C.ribbon.θ C.ribbon.involutive (C.dualConnected hc) root η hη
  refine ⟨γ,hγ,fun z => ?_⟩
  rw [← hd z]
  apply Finset.sum_congr rfl
  intro d _
  by_cases he : C.faceOf d = z <;> simp [he]

/-- The distinguished face receives the opposite of the total assigned to
the other faces. This includes the case of just one face. -/
def faceTurns (root : C.Faces) (ε : ℝ) (z : C.Faces) : ℝ :=
  (if z = root then (Fintype.card C.Faces : ℝ) * ε else 0) - ε

theorem faceTurns_root (root : C.Faces) (ε : ℝ) :
    C.faceTurns root ε root = ((Fintype.card C.Faces : ℝ) - 1) * ε := by
  simp [faceTurns, sub_mul]

theorem faceTurns_other (root : C.Faces) (ε : ℝ) {z : C.Faces} (hz : z ≠ root) :
    C.faceTurns root ε z = -ε := by
  simp [faceTurns, hz]

theorem sum_faceTurns (root : C.Faces) (ε : ℝ) :
    ∑ z, C.faceTurns root ε z = 0 := by
  simp [faceTurns, Finset.sum_sub_distrib]

theorem exists_boundaryFlow (hc : C.ribbon.Connected) (root : C.Faces) (ε : ℝ) :
    ∃ γ : D → ℝ, (∀ d, γ (C.ribbon.θ d) = -γ d) ∧
      ∀ z, (∑ d, if C.faceOf d = z then γ d else 0) = C.faceTurns root ε z :=
  C.exists_faceFlow hc root _ (C.sum_faceTurns root ε)

end IdentitySystem.Diagrams.ClosedDiagram
