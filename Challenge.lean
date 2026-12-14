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

/-!
# Whitehead asphericity: Theorem A and Corollaries B and C

These are the statements of *On the Whitehead asphericity conjecture* by
L. Bartholdi, V. Ionin, A. Kuzminskiy and R. Mikhailov. The proof development
is imported only by `Solution.lean`; this statement imports Mathlib alone.

A two-complex here is a Hausdorff space with a Mathlib `CWComplex` structure
on `Set.univ` and no cells of dimension greater than two. Subcomplexes and
ambient spaces need be neither finite nor connected, unless explicitly stated.
Conclusions about homotopy groups hold at every base point.

Theorem A expresses `H_1(X; ℚ) = 0` by vanishing of the rationalized
abelianization of the fundamental group. The identification with singular
homology is not formalized. The source and ambient space in Theorem A are
in the same universe. Asphericity means vanishing of every higher homotopy
group, rather than contractibility of a universal cover; the equivalence of
these definitions for CW complexes is not formalized here.

The asphericity conclusion of Corollary C is the Whitehead asphericity
conjecture (1941), with the preceding conventions. The additional conclusion
asserts local indicability of the kernel on fundamental groups. No hypothesis
about equations over groups occurs in these statements: the proof development
proves the identity exponent-sum matrix case that it uses.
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
  sorry

/-- **Corollary B.** Every subcomplex of a contractible two-complex is
aspherical and has locally indicable fundamental groups at every base point.
Neither the subcomplex nor the ambient space is required to be finite or connected. -/
theorem aspherical_and_locallyIndicable_of_subcomplex_of_contractible {L : Type u} [TopologicalSpace L] [T2Space L]
    [CWComplex (Set.univ : Set L)] [ContractibleSpace L]
    (hd : DimLETwo (Set.univ : Set L)) (K : CWComplex.Subcomplex (Set.univ : Set L)) :
    Aspherical (K : Set L) ∧ ∀ x : (K : Set L), LocallyIndicable (FundamentalGroup (K : Set L) x) := by
  sorry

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
  sorry

end WhiteheadAsphericity
