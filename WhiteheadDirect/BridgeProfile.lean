import WhiteheadDirect.BridgePieces

/-!
# The exact profile of a restriction to a bridge side

Each retained occurrence has a unique occurrence in the restricted
model. It has the same underlying letter under an injective renaming
and the multiplicity counted from the source subcomplex. This determines
both coordinates at every level, including zero. Letters absent from
the renaming have no retained occurrences and contribute zero.
-/

open Finset Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)
  (A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier))

/-- The data needed to compare indices across the restriction.
The edge bijection refers to the actual cells of the chosen side. -/
structure Reindex (n : Model.{u}) where
  edges : Fin n.edges ≃ RelCWComplex.cell (A : Set m.src.carrier) 1
  letters : Fin n.letters ↪ Fin m.letters
  positions : Fin n.positions ≃ {p : Fin m.positions // 0 < P.copies A (m.X.owner p)}
  labels : ∀ q, letters (n.X.letter (n.W.start q)) = m.X.letter (m.W.start (positions q).val)
  multiplicity : ∀ q, n.X.k (n.X.owner q) = P.copies A (m.X.owner (positions q).val)

def retainedPositions (a : Fin m.letters) (d : ℕ) : Finset (Fin m.positions) :=
  (m.X.occ a).filter fun p => 0 < P.copies A (m.X.owner p) ∧ d ≤ P.copies A (m.X.owner p)

namespace Reindex
variable {P A} {n : Model.{u}} (R : P.Reindex A n)
include R

theorem edge_count : n.edges = Nat.card (RelCWComplex.cell (A : Set m.src.carrier) 1) :=
  (Nat.card_fin n.edges).symm.trans (Nat.card_congr R.edges)

theorem count (a : Fin n.letters) (d : ℕ) :
    (n.X.positions a d).card = (P.retainedPositions A (R.letters a) d).card := by
  apply card_bij (fun q _ => (R.positions q).val)
  · intro q hq
    obtain ⟨hl,hd⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨(m.W.occurs _ _).mpr ?_,(R.positions q).property,?_⟩
    · rw [← R.labels,(n.W.occurs _ _).mp hl]
    · rwa [← R.multiplicity]
  · intro q _ t _ he
    exact R.positions.injective (Subtype.ext he)
  · intro p hp
    obtain ⟨hl,hc,hd⟩ := mem_filter.mp hp
    obtain ⟨q,hq⟩ := R.positions.surjective ⟨p,hc⟩
    have eq : (R.positions q).val = p := congrArg Subtype.val hq
    refine ⟨q,mem_filter.mpr ⟨(n.W.occurs _ _).mpr ?_,?_⟩,eq⟩
    · apply R.letters.injective
      rw [R.labels,eq,(m.W.occurs _ _).mp hl]
    · rwa [R.multiplicity,eq]

theorem absent (a : Fin m.letters) (ha : a ∉ Set.range R.letters) (d : ℕ) :
    (P.retainedPositions A a d).card = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro p hp ⟨hc,_⟩
  obtain ⟨q,hq⟩ := R.positions.surjective ⟨p,hc⟩
  apply ha
  exact ⟨n.X.letter (n.W.start q),by rw [R.labels,hq]; exact (m.W.occurs _ _).mp hp⟩

/-- Summing any statistic which vanishes on an absent letter commutes
with this renaming. -/
theorem sum_counts (f : ℕ → ℕ) (zero : f 0 = 0) (d : ℕ) :
    ∑ a, f (n.X.positions a d).card = ∑ a, f (P.retainedPositions A a d).card := by
  apply Fintype.sum_of_injective R.letters R.letters.injective
  · intro a ha
    rw [R.absent a ha d,zero]
  · intro a
    rw [R.count]

theorem profile_eq : n.complexity = bridgeProfile m.X (P.copies A) := by
  funext d
  exact Prod.ext (R.sum_counts id rfl d) (R.sum_counts present rfl d)

end Reindex

/-- Construct the restricted model with its numbering. The profile,
height and edge count follow from this data. -/
def Restriction : Prop :=
  ¬ (m.f.comp (incl (A : Set m.src.carrier))).Nullhomotopic →
    ∃ (n : Model.{u}) (e : ContinuousMap.HomotopyEquiv A n.src.carrier)
      (r : C(n.tgt.carrier,m.tgt.carrier)),
      Marked n ∧ Nonempty (P.Reindex A n) ∧
      (m.f.comp (incl (A : Set m.src.carrier))).Homotopic (r.comp (n.f.comp e.toFun))

theorem side_of_restriction (h : P.Restriction A) : P.Side A := by
  intro ess
  obtain ⟨n,e,r,mk,⟨R⟩,comm⟩ := h ess
  exact ⟨n,e,r,mk,R.edge_count,R.profile_eq,comm⟩

theorem Restriction.side {P : Polygon m}
    {A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier)}
    (h : P.Restriction A) : P.Side A :=
  P.side_of_restriction A h

theorem afterCut_of_restriction (j : Fin m.edges)
    (build : ∀ A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier),
      ConnectedSpace A → P.src.edge j ∉ A.I 1 → P.Restriction A) :
    P.src.AfterCut Marked j :=
  P.afterCut j (fun A hA he => (build A hA he).side)

end WhiteheadDirect.Model.Polygon
