import WhiteheadDirect.Complexity
import CyclicTowers.Components

/-!
# Elementary reductions of §1

A fold saves a source edge and leaves the levels unchanged. A restriction
to a component after deleting an unused bridge may reduce multiplicities
and saves at least one edge. A cancellation removes positions. We work
out all three comparisons using the same two coordinates as in §§2 and 4.
The existence of a new map with the computed profile is a separate issue.
-/

open Finset CyclicTowers.Counting

namespace WhiteheadDirect

/-- After comparing levels, break ties by the number of source edges. -/
def Improves (M : ℕ) (new old : Profile) (newEdges oldEdges : ℕ) : Prop :=
  Better M new old ∨ ((∀ d ∈ Icc 1 M, new d = old d) ∧ newEdges < oldEdges)

theorem Optimal.excludes {α : Type*} {S : Set α} {p : α → Profile} {height edges : α → ℕ}
    {x : α} (opt : Optimal S p height edges x) {y : α}
    (hy : y ∈ S) (hle : height y ≤ height x) :
    ¬ Improves (height x) (p y) (p x) (edges y) (edges x) := by
  rintro (better | ⟨eq,lt⟩)
  · exact opt.minimal (p y) ⟨y,⟨hy,hle⟩,rfl⟩ better
  · exact (opt.fewest y hy hle eq).not_gt lt

theorem fold_improves (M : ℕ) (p : Profile) {newEdges oldEdges : ℕ}
    (fewer : newEdges < oldEdges) : Improves M p p newEdges oldEdges :=
  .inr ⟨fun _ _ => rfl,fewer⟩

variable {D A V E J P : Type*} (X : Diagram D A V E J P)

/-- In both orientations, a turn from a direction to itself is exactly a
pair of adjacent inverse letters. A predecessor exists also across the
chosen first position of a cyclic word. -/
theorem reduced_of_no_inverse (W : X.CyclicWords)
    (back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p))
    (noInverse : ∀ p, W.start (W.next p) ≠ X.opp (W.start p)) :
    ∀ i, ∀ p ∈ X.occ (X.letter i), X.other i p ≠ i := by
  intro i p hp he
  rcases X.same_or_opposite ((W.occurs _ _).mp hp).symm with h|h
  · subst i
    obtain ⟨q,rfl⟩ := X.predecessor W p
    exact noInverse q (he.symm.trans (back q))
  · subst i
    exact noInverse p ((W.turn p).symm.trans he)

variable [Fintype A]

/-- Types whose multiplicity drops to zero leave the restricted target.
The explicit positivity test also removes them at level zero. -/
def bridgeProfile (k' : J → ℕ) : Profile :=
  countProfile fun a d =>
    ((X.occ a).filter fun p => 0 < k' (X.owner p) ∧ d ≤ k' (X.owner p)).card

theorem bridge_improves (M : ℕ) (k' : J → ℕ) (le : ∀ j, k' j ≤ X.k j)
    {newEdges oldEdges : ℕ} (fewer : newEdges < oldEdges) :
    Improves M (bridgeProfile X k') (profile X) newEdges oldEdges := by
  have weak (t : ℕ) : bridgeProfile X k' t = profile X t ∨
      BetterLevel (bridgeProfile X k' t) (profile X t) := by
    unfold bridgeProfile
    apply counts_down
    intro a
    apply card_le_card
    intro p hp
    obtain ⟨ho,hk⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ho,hk.2.trans (le (X.owner p))⟩
  by_cases eq : ∀ d ∈ Icc 1 M, bridgeProfile X k' d = profile X d
  · exact .inr ⟨eq,fewer⟩
  · push Not at eq
    obtain ⟨d,hd,diff⟩ := eq
    exact .inl (better_of_tail hd (fun t _ => weak t) ((weak d).resolve_left diff))

variable [DecidableEq P]

/-- Delete precisely the selected positions in the target words. -/
def cancelProfile (R : Finset P) : Profile :=
  countProfile fun a d => (X.positions a d \ R).card

/-- This covers cancellation across the chosen cyclic basepoint too.
No particular order of the erased positions is needed in this comparison. -/
theorem cancel_improves {M : ℕ} (bound : ∀ j, X.k j ≤ M) (R : Finset P)
    (loss : ∃ a, ∃ p ∈ X.occ a, p ∈ R ∧ 0 < X.k (X.owner p)) :
    Better M (cancelProfile X R) (profile X) := by
  obtain ⟨a,p,hp,hR,hk⟩ := loss
  unfold cancelProfile
  apply counts_improve X _ (d := X.k (X.owner p)) (mem_Icc.mpr ⟨hk,bound _⟩)
  · exact fun _ _ _ => card_le_card sdiff_subset
  · refine ⟨a,card_lt_card ⟨sdiff_subset,?_⟩⟩
    intro sub
    exact (mem_sdiff.mp (sub (mem_filter.mpr ⟨hp,le_rfl⟩))).2 hR

end WhiteheadDirect
