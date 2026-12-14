module

public import IdentitySystem.Mixer
public import IdentitySystem.BandMatrix
public import OAI.GroupTheory.Kervaire.Rotations

/-! The fixed-space estimate on the actual darts of a closed diagram. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open OAI.KervaireMatrix OAI.KervaireFixed OAI.KervaireSpectral
open scoped Matrix.Norms.L2Operator

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype V]

/-- At each negative occurrence in a row take one copy of its unknown. -/
def auxBlocks (j : Fin m) :
    UMap (Fixed.Inputs C.Copies) (Mat (Letters.AuxCopies rows C.Copies j)) :=
  Fixed.repeatBlocks C.Copies (Letters.auxRow rows j)

variable [Fintype D] (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)

def dartMixer (X : unitary (Fixed.Inputs C.Copies)) : Mat D :=
  Fixed.mixer (C.letterEquiv hw) (Fixed.mixUnitary X C.auxBlocks)

def bandOp (γ : D → ℝ) : Mat D :=
  monomial C.ribbon.θ (fun d => scalarRotation (γ d))

def bandProduct (X : unitary (Fixed.Inputs C.Copies)) (γ : D → ℝ) : Mat D :=
  C.dartMixer hw X * C.bandOp γ

theorem dartMixer_star (X : unitary (Fixed.Inputs C.Copies)) :
    star (C.dartMixer hw X) = C.dartMixer hw X :=
  Fixed.mixer_star _ _

omit [Fintype D] [Fintype V] in
theorem bandOp_star (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    star (C.bandOp γ) = C.bandOp γ :=
  monomial_selfadjoint _ C.ribbon.involutive _ (fun d => by rw [hγ, star_scalarRotation])

variable [DecidableEq D]

theorem dartMixer_sq (X : unitary (Fixed.Inputs C.Copies)) :
    C.dartMixer hw X * C.dartMixer hw X = 1 :=
  Fixed.mixer_sq _ _

theorem dartMixer_unitary (X : unitary (Fixed.Inputs C.Copies)) :
    C.dartMixer hw X ∈ unitary (Mat D) :=
  Fixed.mixer_unitary _ _

theorem bandProduct_unitary (X : unitary (Fixed.Inputs C.Copies)) (γ : D → ℝ) :
    C.bandProduct hw X γ ∈ unitary (Mat D) :=
  (unitary _).mul_mem (C.dartMixer_unitary hw X)
    (monomial_unitary _ _ fun d => scalarRotation_unitary (γ d))

/-- The mixer conjugates the product to its adjoint. -/
theorem bandProduct_conj (X : unitary (Fixed.Inputs C.Copies))
    (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    C.dartMixer hw X * C.bandProduct hw X γ * C.dartMixer hw X =
      star (C.bandProduct hw X γ) := by
  unfold bandProduct
  rw [← mul_assoc, C.dartMixer_sq, one_mul, star_mul, C.dartMixer_star, C.bandOp_star γ hγ]

/-- For each choice of phases on the bands there is a *single* mixer on all
row copies giving the required dimension on the actual dart coordinates. -/
theorem fixed_darts (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    ∃ X : unitary (Fixed.Inputs C.Copies),
      2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) ≤
        fixedDim (C.bandProduct hw X γ) := by
  obtain ⟨Y,hY⟩ := C.band_matrix hw (fun d => scalarRotation (γ d))
    (fun d => scalarRotation_unitary _) (fun d => by rw [hγ, star_scalarRotation])
  obtain ⟨X,hX⟩ := Fixed.fixed_on_darts (K := C.Copies)
    (L := Letters.AuxCopies rows C.Copies) (C.letterEquiv hw) C.auxBlocks Y
  refine ⟨X, ?_⟩
  unfold bandProduct bandOp dartMixer
  rw [hY]
  simp only [Copies, Fintype.card_fin] at hX
  exact hX

end IdentitySystem.Diagrams.ClosedDiagram
