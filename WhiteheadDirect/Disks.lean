import CyclicTowers.Components
import WhiteheadDirect.Elementary

/-!
The source word above each target face is specified position by position.
Number its copies from 0 to k - 1. The endpoint of each occurrence is a
genuine end of a source edge, so a loop still has two different ends.
In particular the hypotheses on flags used in the count follow from
these data, rather than being separate geometric inequalities.
-/
open Finset CyclicTowers.Counting
namespace WhiteheadDirect
variable {D A V E J P : Type*}

def reverseEnd (e : E × Bool) : E × Bool := (e.1,!e.2)

@[simp] theorem reverseEnd_twice (e : E × Bool) : reverseEnd (reverseEnd e) = e := by
  simp [reverseEnd]

/-- An orientation of each occurrence in each disk upstairs. Values at
indices greater than or equal to the multiplicity are immaterial. -/
structure Disks (X : Diagram D A V E J P) (W : X.CyclicWords) where
  endAt : P → ℕ → E × Bool
  consistent : ∀ (e : E) (b : Bool), X.label (e, !b) = X.opp (X.label (e,b))
  labels : ∀ p t, t < X.k (X.owner p) → X.label (endAt p t) = W.start p
  joins : ∀ p t, t < X.k (X.owner p) →
    X.vertex (reverseEnd (endAt p t)) = X.vertex (endAt (W.next p) t)
  flags_start : ∀ p e, e ∈ X.flags (W.start p) p ↔
    ∃ t, t < X.k (X.owner p) ∧ endAt p t = e
  flags_end : ∀ p e, e ∈ X.flags (X.opp (W.start p)) p ↔
    ∃ t, t < X.k (X.owner p) ∧ reverseEnd (endAt p t) = e

namespace Disks
variable {X : Diagram D A V E J P} {W : X.CyclicWords} (U : Disks X W)

def Uses (e : E) : Prop := ∃ p t, t < X.k (X.owner p) ∧ (U.endAt p t).1 = e

theorem label_end (p : P) (t : ℕ) (ht : t < X.k (X.owner p)) :
    X.label (reverseEnd (U.endAt p t)) = X.opp (W.start p) :=
  (U.consistent _ _).trans (congrArg X.opp (U.labels p t ht))

/-- The two inverse letters at a turn lift to the same edge traversed
in opposite directions, even across a cyclic basepoint. -/
theorem inverse_lifts (loc : X.LocallyInjective) (p : P)
    (inv : W.start (W.next p) = X.opp (W.start p))
    (t : ℕ) (ht : t < X.k (X.owner p)) :
    U.endAt (W.next p) t = reverseEnd (U.endAt p t) := by
  apply loc _ _ (U.joins _ _ ht).symm
  rw [U.labels _ _ (by rw [W.same]; exact ht),inv,U.label_end p t ht]

theorem used_ends (used : ∀ e, U.Uses e) (e : E × Bool) :
    ∃ i, ∃ p ∈ X.occ (X.letter i), e ∈ X.flags i p := by
  obtain ⟨p,t,ht,h⟩ := used e.1
  by_cases b : (U.endAt p t).2 = e.2
  · exact ⟨W.start p,p,(W.occurs _ _).mpr rfl,(U.flags_start p e).mpr
      ⟨t,ht,Prod.ext h b⟩⟩
  · have hb : (!(U.endAt p t).2) = e.2 := by
      cases h₁ : (U.endAt p t).2 <;> cases h₂ : e.2 <;> simp_all
    exact ⟨X.opp (W.start p),p,(W.occurs _ _).mpr (X.letter_opp _).symm,
      (U.flags_end p e).mpr ⟨t,ht,Prod.ext h hb⟩⟩

include U in
theorem turn_realized (back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p))
    (i : D) (p : P) (hp : p ∈ X.occ (X.letter i)) (e : E × Bool) (he : e ∈ X.flags i p) :
    X.label e = i ∧ ∃ f, X.vertex f = X.vertex e ∧ X.label f = X.other i p := by
  rcases X.same_or_opposite ((W.occurs _ _).mp hp).symm with h|h
  · subst i
    obtain ⟨q,rfl⟩ := X.predecessor W p
    obtain ⟨t,ht,rfl⟩ := (U.flags_start _ _).mp he
    have hh : t < X.k (X.owner q) := by rwa [W.same] at ht
    exact ⟨U.labels _ _ ht,_,U.joins _ _ hh,(U.label_end q t hh).trans (back q).symm⟩
  · subst i
    obtain ⟨t,ht,rfl⟩ := (U.flags_end _ _).mp he
    have hh : t < X.k (X.owner (W.next p)) := by rwa [W.same]
    exact ⟨U.label_end _ _ ht,_,(U.joins _ _ ht).symm,
      (U.labels _ _ hh).trans (W.turn p).symm⟩

theorem turns (back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p))
    (vertices : Function.Surjective X.vertex) (used : ∀ e, U.Uses e)
    (reduced : ∀ p, W.start (W.next p) ≠ X.opp (W.start p)) : X.Turns where
  reduced := reduced_of_no_inverse X W back reduced
  realized := U.turn_realized back
  used := by
    intro v
    obtain ⟨e,rfl⟩ := vertices v
    obtain ⟨i,p,h,h'⟩ := U.used_ends used e
    exact ⟨i,p,h,e,h',rfl⟩

end Disks
end WhiteheadDirect
