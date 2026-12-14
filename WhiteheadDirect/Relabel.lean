import WhiteheadDirect.WordRoseData
import WhiteheadDirect.PolygonGraph
import WhiteheadDirect.OccurrenceList
import WhiteheadDirect.ReattachMap
import WhiteheadDirect.ReattachTarget
import WhiteheadDirect.IntervalTarget

/-!
# Relabelling the edges of a polygonal map

A new name is assigned to each edge and each occurrence. A letter map
forgets the names. The old copies, the subdivision and the signs stay
fixed, so the very same characteristic maps still close up upstairs.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m}

structure Relabel (m : Model.{u}) where
  l : ℕ
  d : ℕ
  dir : Fin d ≃ Fin l × Bool
  name : Fin m.edges → Fin l
  occ : Fin m.positions → Fin l
  forget : Fin l → Fin m.letters
  onto : Function.Surjective name
  old : ∀ e, forget (name e) = m.X.letter (m.X.label (e,true))
  lift : ∀ p t, t < m.X.k (m.X.owner p) → name (m.disks.endAt p t).1 = occ p

namespace Relabel
variable (N : Relabel m) (P : Polygon m)

def pair (p : Fin m.positions) := (N.occ p,(m.X.direction (m.W.start p)).2)
def word (j : Fin m.faces) := (P.tgt.positions j).map N.pair

def graph (P : Polygon m) : GraphIndex m.src (Fin m.vertices) (Fin m.edges) :=
  ⟨m.vert,P.src.edge⟩

def table : WordMap m.src (Fin m.vertices) (Fin m.edges) (Fin N.d) (Fin N.l)
    (Fin m.faces) (Fin m.positions) where
  graph := graph P
  dir := N.dir
  label a := N.dir.symm (N.name a.1,(m.X.direction (m.X.label a)).2)
  start p := N.dir.symm (N.pair p)
  owner := m.X.owner
  k := m.X.k
  ends := m.disks.endAt
  word := P.tgt.positions
  cycle := P.cycle
  consistent e b := by
    simp only [m.disks.consistent,CyclicTowers.Counting.Diagram.opp,Equiv.apply_symm_apply]
  reads p t h := by rw [N.lift p t h,m.disks.labels p t h]; rfl
  path j k s := m.faceAt (P.face ⟨j,k⟩) (Rose.square s 0)
  closed j k := P.sides _ 1 0 (.inr (.inl rfl))
  follows := P.bottom

theorem oldEnd (a : m.End) : N.forget (N.name a.1) = m.X.letter (m.X.label a) := by
  rw [N.old]
  rcases a with ⟨e,_|_⟩
  · exact (m.X.letter_opp _).symm.trans (congrArg m.X.letter (m.disks.consistent e true).symm)
  · rfl

theorem oldOcc (p : Fin m.positions) : N.forget (N.occ p) = m.X.letter (m.W.start p) := by
  rw [← N.lift p 0 (m.pos _),N.oldEnd,m.disks.labels _ _ (m.pos _)]

theorem word_ne (j : Fin m.faces) : N.word P j ≠ [] := by
  simp [word,P.nonempty_word j]

variable (B : WordRose.{u} (Fin m.faces) (Fin N.l) (N.word P))

theorem interval (j : Fin m.faces) (p : Fin m.positions) (u v : List (Fin m.positions))
    (w : P.tgt.positions j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    B.loop j s = B.b.edge (N.occ p) (if (m.X.direction (m.W.start p)).2 then t else unitInterval.symm t) := by
  apply B.interval j (N.pair p) (u.map N.pair) (v.map N.pair) _ t s
  · simpa only [word,List.length_map] using time
  · rw [word,w,List.map_append,List.map_cons]

theorem portion (j : Fin m.faces) (s : I) :
    ∃ p u v, ∃ t : I, P.tgt.positions j = u ++ p :: v ∧
      (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ) :=
  divide _ (P.nonempty_word j) _ (mul_nonneg s.2.1 (Nat.cast_nonneg _))
    (mul_le_of_le_one_left (Nat.cast_nonneg _) s.2.2)

end Relabel
end WhiteheadDirect.Model.Polygon
