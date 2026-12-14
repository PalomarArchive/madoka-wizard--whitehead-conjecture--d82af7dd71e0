import WhiteheadDirect.Model

/-!
# Source diagrams under folds

Quotient the vertices and oriented ends of the source graph. The quotient
respects reversal and identifies only ends of the same label whose vertices
are identified. The attaching walks descend position by position, while
the target words and their multiplicities remain unchanged.
-/

open Finset CyclicTowers.Counting
namespace WhiteheadDirect.Model
universe u

/-- A quotient of the oriented ends and vertices of a numbered source graph. -/
structure EndQuotient (m : Model.{u}) (v e : ℕ) where
  vert : Fin m.vertices → Fin v
  send : Fin m.edges × Bool → Fin e × Bool
  vertex : Fin e × Bool → Fin v
  label : Fin e × Bool → Fin m.dirs
  ontoV : Function.Surjective vert
  ontoE : Function.Surjective send
  starts : ∀ a, vertex (send a) = vert (m.X.vertex a)
  reads : ∀ a, label (send a) = m.X.label a
  reverse : ∀ a, send (reverseEnd a) = reverseEnd (send a)

namespace EndQuotient

variable {m : Model.{u}} {v e : ℕ}

/-- The vertex and label functions descend uniquely because they agree
on every fibre of the quotient map on oriented ends. -/
noncomputable def of_surjective (vert : Fin m.vertices → Fin v)
    (send : Fin m.edges × Bool → Fin e × Bool)
    (ontoV : Function.Surjective vert) (ontoE : Function.Surjective send)
    (reverse : ∀ a, send (reverseEnd a) = reverseEnd (send a))
    (compatible : ∀ a b, send a = send b →
      vert (m.X.vertex a) = vert (m.X.vertex b) ∧ m.X.label a = m.X.label b) :
    EndQuotient m v e where
  vert := vert
  send := send
  vertex b := vert (m.X.vertex (ontoE b).choose)
  label b := m.X.label (ontoE b).choose
  ontoV := ontoV
  ontoE := ontoE
  starts a := (compatible _ _ (ontoE (send a)).choose_spec).1
  reads a := (compatible _ _ (ontoE (send a)).choose_spec).2
  reverse := reverse

variable (d : EndQuotient m v e)

/-- An occurrence remembers the image of the whole set of ends above it.
Several old ends can now contribute the same new end. -/
def diagram : Diagram (Fin m.dirs) (Fin m.letters) (Fin v) (Fin e)
    (Fin m.faces) (Fin m.positions) where
  direction := m.X.direction
  vertex := d.vertex
  label := d.label
  k := m.X.k
  occ := m.X.occ
  owner := m.X.owner
  other := m.X.other
  flags i p := (m.X.flags i p).image d.send

def words : d.diagram.CyclicWords where
  start := m.W.start
  next := m.W.next
  occurs := m.W.occurs
  nonempty := m.W.nonempty
  same := m.W.same
  cyclic := m.W.cyclic
  turn := m.W.turn

theorem back (p : Fin m.positions) :
    d.diagram.other (d.words.start (d.words.next p)) (d.words.next p) =
      d.diagram.opp (d.words.start p) :=
  m.back p

theorem consistent (a : Fin e × Bool) :
    d.label (reverseEnd a) = m.X.opp (d.label a) := by
  obtain ⟨b,rfl⟩ := d.ontoE a
  rw [← d.reverse,d.reads,d.reads]
  exact m.disks.consistent b.1 b.2

/-- The descended attaching walks have the same indices and lengths.
In particular, no local injectivity of the quotient is used here. -/
def disks : Disks d.diagram d.words where
  endAt p t := d.send (m.disks.endAt p t)
  consistent i b := d.consistent (i,b)
  labels p t ht := (d.reads _).trans (m.disks.labels p t ht)
  joins p t ht := by
    change d.vertex (reverseEnd (d.send (m.disks.endAt p t))) =
      d.vertex (d.send (m.disks.endAt (m.W.next p) t))
    rw [← d.reverse,d.starts,d.starts,m.disks.joins p t ht]
  flags_start p b := by
    change b ∈ (m.X.flags (m.W.start p) p).image d.send ↔ _
    rw [mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (m.disks.flags_start p a).mp ha
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,(m.disks.flags_start p _).mpr ⟨t,ht,rfl⟩,rfl⟩
  flags_end p b := by
    change b ∈ (m.X.flags (m.X.opp (m.W.start p)) p).image d.send ↔ _
    rw [mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (m.disks.flags_end p a).mp ha
      exact ⟨t,ht,(d.reverse _).symm⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,(m.disks.flags_end p _).mpr ⟨t,ht,rfl⟩,d.reverse _⟩

theorem incident (ess : m.Essential) : Function.Surjective d.diagram.vertex := by
  intro x
  obtain ⟨y,rfl⟩ := d.ontoV x
  obtain ⟨a,rfl⟩ := m.incident ess y
  exact ⟨d.send a,d.starts a⟩

/-- The unoriented image is independent of which end is chosen. -/
theorem send_fst (a : Fin m.edges × Bool) :
    (d.send a).1 = (d.send (a.1,true)).1 := by
  rcases a with ⟨i,_|_⟩
  · have eq := congrArg Prod.fst (d.reverse (i,true))
    exact eq
  · rfl

theorem uses (i : Fin m.edges) (hi : m.disks.Uses i) :
    d.disks.Uses (d.send (i,true)).1 := by
  obtain ⟨p,t,ht,rfl⟩ := hi
  exact ⟨p,t,ht,d.send_fst _⟩

theorem uses_iff (i : Fin e) :
    d.disks.Uses i ↔ ∃ j, m.disks.Uses j ∧ (d.send (j,true)).1 = i := by
  constructor
  · rintro ⟨p,t,ht,rfl⟩
    exact ⟨_,⟨p,t,ht,rfl⟩,(d.send_fst _).symm⟩
  · rintro ⟨j,hj,rfl⟩
    exact d.uses j hj

theorem profile_eq : profile d.diagram = m.complexity := rfl

end EndQuotient
end WhiteheadDirect.Model
