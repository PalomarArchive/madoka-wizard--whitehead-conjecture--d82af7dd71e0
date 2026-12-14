module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import WhiteheadDirect

/-!
# Proofs of the Whitehead asphericity Challenge

The definitions and theorem statements below are copied from `Challenge.lean`.
This module imports the full proof development and applies its three theorems.
The copied definitions and Mathlib's continuous subtype inclusion are
definitionally equal to those used by the library. Comparator checks the
statement correspondence and permitted axioms independently of these comments.
-/

@[expose] public section

open Topology
open scoped Topology.Homotopy TensorProduct

namespace WhiteheadAsphericity

universe u

/-- The given CW structure has no cells in dimensions above two. The topology
and CW structure are part of the hypotheses, not reconstructed from this predicate. -/
def DimLETwo {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C] : Prop :=
  ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)

/-- Every homotopy group of degree at least two vanishes at every base point.
This definition does not use a universal cover; its equivalence with the
contractible-universal-cover definition for CW complexes is not formalized here. -/
def Aspherical (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (n : ℕ), Subsingleton (π_ (n+2) X x)

/-- Every nontrivial finitely generated subgroup admits a surjection onto the
infinite cyclic group, written multiplicatively. -/
def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Nontrivial H → ∃ q : H →* Multiplicative ℤ, Function.Surjective q

/-- The rationalized abelianization `ℚ ⊗[ℤ] G_ab`. For a fundamental group this
represents first rational homology; the identification with singular homology
is not formalized. `Subsingleton` expresses vanishing of this module. -/
abbrev RationalAbelianization (G : Type*) [Group G] :=
  ℚ ⊗[ℤ] Additive (Group.Abelianization G)

/-- **Theorem A.** Every map from a finite connected two-complex with vanishing
rationalized fundamental-group abelianization to a subcomplex of a contractible
two-complex is nullhomotopic. The two ambient types share a universe; the
homology condition uses the algebraic surrogate documented above. -/
theorem nullhomotopic_of_subcomplex_of_contractible
    {X E : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)] [ContractibleSpace E]
    (hd : DimLETwo (Set.univ : Set E)) (S : CWComplex.Subcomplex (Set.univ : Set E))
    (dx : DimLETwo (Set.univ : Set X)) [CWComplex.Finite (Set.univ : Set X)]
    [ConnectedSpace X] (x : X)
    (h₁ : Subsingleton (RationalAbelianization (FundamentalGroup X x)))
    (f : C(X,(S : Set E))) : f.Nullhomotopic := by
  exact WhiteheadDirect.nullhomotopic_of_subcomplex_of_contractible hd S dx x h₁ f

/-- **Corollary B.** Every subcomplex of a contractible two-complex is
aspherical and has locally indicable fundamental groups at every base point.
Neither the subcomplex nor the ambient space is required to be finite or connected. -/
theorem aspherical_and_locallyIndicable_of_subcomplex_of_contractible {L : Type u} [TopologicalSpace L] [T2Space L]
    [CWComplex (Set.univ : Set L)] [ContractibleSpace L]
    (hd : DimLETwo (Set.univ : Set L)) (K : CWComplex.Subcomplex (Set.univ : Set L)) :
    Aspherical (K : Set L) ∧ ∀ x : (K : Set L), LocallyIndicable (FundamentalGroup (K : Set L) x) := by
  exact WhiteheadDirect.corollaryB hd K

/-- **Corollary C.** Every subcomplex of an aspherical two-complex is
aspherical (Whitehead's conjecture); at each base point the kernel of the
homomorphism induced by inclusion is locally indicable. The inclusion below
is Mathlib's ordinary continuous subtype inclusion. No finiteness or
connectedness hypothesis is imposed. -/
theorem whitehead_asphericity {L : Type u}
    [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : Aspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) :
    Aspherical (K : Set L) ∧ ∀ x : (K : Set L),
      LocallyIndicable (FundamentalGroup.map (ContinuousMap.subtypeVal (K : Set L)) x).ker := by
  exact WhiteheadDirect.whitehead hd hL K

end WhiteheadAsphericity
