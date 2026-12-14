import WhiteheadDirect.Model
import WhiteheadDirect.Elementary

/-!
# Counting after erasing positions

Reindex the positions of the shortened words by their old occurrences.
Preservation of their letters and multiplicities determines both counts
at every level. Letters which no longer occur need not be retained.
-/

open Finset CyclicTowers.Counting
namespace WhiteheadDirect.Model
universe u

/-- Incidence data comparing the shortened words with the original ones. -/
structure CancelCounts (m n : Model.{u}) (R : Finset (Fin m.positions)) where
  relabel : Fin n.letters ↪ Fin m.letters
  position : Fin n.positions ≃ {p : Fin m.positions // p ∉ R}
  reads : ∀ p, relabel (n.X.letter (n.W.start p)) =
    m.X.letter (m.W.start (position p).val)
  copies : ∀ p, n.X.k (n.X.owner p) = m.X.k (m.X.owner (position p).val)

namespace CancelCounts

variable {m n : Model.{u}} {R : Finset (Fin m.positions)} (w : CancelCounts m n R)

include w in
theorem height_le : n.height ≤ m.height := by
  apply Finset.sup_le
  intro j _
  obtain ⟨p,hp⟩ := n.W.nonempty j
  rw [← hp,w.copies]
  exact m.bound _

/-- At any level the positions over one new letter are exactly the
surviving positions over its old label. -/
theorem card_eq (a : Fin n.letters) (d : ℕ) :
    (n.X.positions a d).card = (m.X.positions (w.relabel a) d \ R).card := by
  refine card_bij (fun p _ => (w.position p).val) ?_ ?_ ?_
  · intro p hp
    obtain ⟨ho,hk⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(m.W.occurs _ _).mpr ?_,?_⟩,(w.position p).property⟩
    · rw [← w.reads,(n.W.occurs _ _).mp ho]
    · rwa [← w.copies]
  · exact fun _ _ _ _ h => w.position.injective (Subtype.ext h)
  · intro p hp
    obtain ⟨ho,hR⟩ := mem_sdiff.mp hp
    obtain ⟨hr,hk⟩ := mem_filter.mp ho
    obtain ⟨t,ht⟩ := w.position.surjective ⟨p,hR⟩
    have he : (w.position t).val = p := congrArg Subtype.val ht
    refine ⟨t,mem_filter.mpr ⟨(n.W.occurs _ _).mpr ?_,?_⟩,he⟩
    · apply w.relabel.injective
      rw [w.reads,he]
      exact (m.W.occurs _ _).mp hr
    · rwa [w.copies,he]

/-- A letter outside the new alphabet has no surviving occurrence. -/
theorem absent (a : Fin m.letters) (ha : a ∉ univ.map w.relabel) (d : ℕ) :
    m.X.positions a d \ R = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨ho,hR⟩ := mem_sdiff.mp hp
  obtain ⟨t,ht⟩ := w.position.surjective ⟨p,hR⟩
  have he : (w.position t).val = p := congrArg Subtype.val ht
  apply ha
  refine mem_map.mpr ⟨n.X.letter (n.W.start t),mem_univ _,?_⟩
  rw [w.reads,he]
  exact (m.W.occurs _ _).mp (mem_filter.mp ho).1

include w in
private theorem sum_eq (d : ℕ) (g : ℕ → ℕ) (hz : g 0 = 0) :
    (∑ a, g (n.X.positions a d).card) = ∑ a, g (m.X.positions a d \ R).card := by
  calc
    _ = ∑ a ∈ univ.map w.relabel, g (m.X.positions a d \ R).card := by
      rw [sum_map]
      exact sum_congr rfl fun a _ => congrArg g (w.card_eq a d)
    _ = _ := sum_subset (subset_univ _) fun a _ ha => by
      rw [w.absent a ha d,card_empty,hz]

include w in
theorem profile_eq : n.complexity = cancelProfile m.X R := by
  funext d
  exact Prod.ext (w.sum_eq d id rfl) (w.sum_eq d present rfl)

end CancelCounts
end WhiteheadDirect.Model
