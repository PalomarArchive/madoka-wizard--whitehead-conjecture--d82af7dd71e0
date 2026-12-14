module

public import OAI.GroupTheory.Kervaire.SignedIncidence

/-! Common definitions for a family of coupled incidence maps. -/
@[expose] public section

noncomputable section

open OAI OAI.KervaireIncidenceCurrent
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]

abbrev Inputs (K : ι → Type) := ∀ i, Mat (K i)
abbrev Target (K R : ι → Type) := ∀ i, Mat (K i ⊕ R i)
abbrev Frames (K R : ι → Type) := ∀ i, Alg (K i) (R i)
abbrev Tangents (K R : ι → Type) [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] :=
  ∀ i, Horizontal (K i) (R i)

def xs (p : Frames K R) : Inputs K := fun i => (p i).1

def inc (F : ℝ × Inputs K → Target K R) (q : ℝ × Frames K R) : Target K R :=
  fun i => F (q.1, xs q.2) i * (q.2 i).2.1 *
    diag 1 (star (q.2 i).2.2) * star (q.2 i).2.1

def modelF (q : ℝ × Inputs K) : Target K R := fun i => diag (q.2 i) (-1)

def dirs (h : Tangents K R) : skewAdjoint.submodule ℝ (Frames K R) :=
  ⟨fun i => (direction (h i)).val, funext fun i => (direction (h i)).property⟩

def frameAt (p : unitary (Frames K R)) (i : ι) : unitary (Alg (K i) (R i)) :=
  ⟨p.val i, congrFun p.property.1 i, congrFun p.property.2 i⟩

end IdentitySystem.Fixed
