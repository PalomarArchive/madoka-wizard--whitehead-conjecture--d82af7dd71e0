/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCeti/Topology/CWComplex/Classical/CompactSupport.lean,
TauCetiProject/TauCeti, commit 22551463964c5558f34eb05c0bf847b3daa36760.
See LICENSE-TauCeti. Changes: specialize to ordinary CW complexes, use
the discrete-subtype criterion, and adapt imports and namespace.
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# Compact subsets meet only finitely many open cells

The ambient complex may have infinitely many cells. No local finiteness
is required. The argument applies even to a compact set which is only
partially contained in the complex.
-/

open Set Topology Topology.RelCWComplex

namespace WhiteheadDirect

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C S : Set X} [CWComplex C]

lemma isClosed_of_finite_inter_openCell (hSC : S ⊆ C)
    (hS : ∀ n (i : cell C n), (S ∩ openCell n i).Finite) : IsClosed S :=
  isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell (D := ∅) hSC
    (by simp) fun n _ i => Or.inl (hS n i).isClosed

/-- Every subset of the chosen points is closed, hence their subtype
has the discrete topology. -/
lemma isDiscrete_of_finite_inter_openCell (hSC : S ⊆ C)
    (hS : ∀ n (i : cell C n), (S ∩ openCell n i).Finite) : IsDiscrete S := by
  refine ⟨discreteTopology_iff_forall_isClosed.mpr ?_⟩
  intro T
  have sub : Subtype.val '' T ⊆ S := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have closed := isClosed_of_finite_inter_openCell (sub.trans hSC)
    (fun n i => (hS n i).subset (inter_subset_inter_left _ sub))
  simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
    closed.preimage (continuous_subtype_val : Continuous (Subtype.val : S → X))

theorem finite_setOf_nonempty_inter_openCell_of_isCompact {K : Set X} (hK : IsCompact K) :
    {a : Σ n, cell C n | (K ∩ openCell a.1 a.2).Nonempty}.Finite := by
  let A := {a : Σ n, cell C n | (K ∩ openCell a.1 a.2).Nonempty}
  choose x hxK hxO using fun a : A => a.property
  have hx {a : A} {m : ℕ} {j : cell C m} (h : x a ∈ openCell m j) : a.val = ⟨m,j⟩ :=
    eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨x a,hxO a,h⟩)
  have hxinj : Function.Injective x := fun a b hab => Subtype.ext (hx (hab ▸ hxO b))
  have hSC : range x ⊆ C := range_subset_iff.2 fun a => openCell_subset_complex _ _ (hxO a)
  have hS (n : ℕ) (i : cell C n) : (range x ∩ openCell n i).Finite := by
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨⟨a,rfl⟩,ha⟩ _ ⟨⟨b,rfl⟩,hb⟩
    exact congrArg x (Subtype.ext ((hx ha).trans (hx hb).symm))
  have hcompact : IsCompact (range x) :=
    hK.of_isClosed_subset (isClosed_of_finite_inter_openCell hSC hS)
      (range_subset_iff.2 hxK)
  have : Finite A := (finite_range_iff hxinj).1
    (hcompact.finite (isDiscrete_of_finite_inter_openCell hSC hS))
  exact Set.toFinite A

end WhiteheadDirect
