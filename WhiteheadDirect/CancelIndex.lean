import WhiteheadDirect.CancelTurn
import WhiteheadDirect.OccurrenceList
import WhiteheadDirect.CancelCounts

/-!
# Numbering the surviving occurrences after one cancellation

Keep the original graph indices, orientations, faces and copy numbers.
Only the surviving positions receive new numbers, preserving their
order on each face and the corresponding parametrized edge intervals.
-/

open Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (T : Turn m)

def old (j : Fin m.faces) := (P.tgt.positions j).filter (m.erasePair T.p)

structure CancelIndex where
  r : ℕ
  pos : Fin r ≃ {a : Fin m.positions // a ∉ ({T.p,m.W.next T.p} : Finset _)}
  lists : OccurrenceList (fun q => (pos q).val) (fun q => m.X.owner (pos q).val)
    (fun j => (P.tgt.positions j).filter (m.erasePair T.p))

theorem cancelIndex : Nonempty (P.CancelIndex T) := by
  let R := {a : Fin m.positions // a ∉ ({T.p,m.W.next T.p} : Finset _)}
  let pos := (Finite.equivFin R).symm
  have mem (j : Fin m.faces) (a : Fin m.positions) :
      a ∈ P.old T j ↔ ∃ q, (pos q).val = a ∧ m.X.owner (pos q).val = j := by
    rw [old,List.mem_filter,P.tgt.owner,erasePair,decide_eq_true_eq]
    constructor
    · rintro ⟨ho,ha⟩
      obtain ⟨q,hq⟩ := pos.surjective ⟨a,ha⟩
      have eq : (pos q).val = a := congrArg Subtype.val hq
      exact ⟨q,eq,(congrArg m.X.owner eq).trans ho⟩
    · rintro ⟨q,rfl,ho⟩
      exact ⟨ho,(pos q).property⟩
  obtain ⟨lists⟩ := OccurrenceList.exists_list (fun q => (pos q).val)
    (fun q => m.X.owner (pos q).val) (P.old T)
    (fun _ _ h => pos.injective (Subtype.ext h)) mem
    (fun j => (P.tgt.unique j).filter _) (P.cancel_ne T.p T.inv)
  exact ⟨⟨_,pos,lists⟩⟩

namespace CancelIndex
variable {P : Polygon m} {T : Turn m} (C : P.CancelIndex T)

def table (A : Stage.{u}) (G : GraphIndex A (Fin m.vertices) (Fin m.edges))
    (path : ∀ j, Fin (m.X.k j) → I → A.carrier)
    (closed : ∀ j k, path j k 1 = path j k 0)
    (follows : ∀ j (k : Fin (m.X.k j)) a u v,
      (P.tgt.positions j).filter (m.erasePair T.p) = u ++ a :: v → ∀ t s : I,
      (s : ℝ) * (((P.tgt.positions j).filter (m.erasePair T.p)).length : ℝ) =
        (v.length : ℝ) + (t : ℝ) →
      path j k s = G.walk (m.disks.endAt a k.val) t) :
    WordMap A (Fin m.vertices) (Fin m.edges) (Fin m.dirs) (Fin m.letters)
      (Fin m.faces) (Fin C.r) where
  graph := G
  dir := m.X.direction
  label := m.X.label
  start q := m.W.start (C.pos q).val
  owner q := m.X.owner (C.pos q).val
  k := m.X.k
  ends q := m.disks.endAt (C.pos q).val
  word := C.lists.word
  cycle := C.lists.cycle
  consistent := m.disks.consistent
  reads q := m.disks.labels (C.pos q).val
  path := path
  closed := closed
  follows j k q u v word t s time := by
    let idx := fun q => (C.pos q).val
    apply follows j k (idx q) (u.map idx) (v.map idx) _ t s
    · rw [← C.lists.map j,List.length_map,List.length_map]
      exact time
    · rw [← C.lists.map j,word,List.map_append,List.map_cons]

end CancelIndex
end WhiteheadDirect.Model.Polygon
