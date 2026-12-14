module

public import WhiteheadDirect.PivotBlock

/-!
# Data of the expanded graph of a pivot cut

Each vertex becomes a pair of vertices joined by an oriented edge
from the complementary side to the chosen side. The original edges
are still present. A turn crossing the cut traverses a joining edge.
-/

@[expose] public section

namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (H : Finset (Fin m.dirs))

abbrev expandPos := Fin m.positions ⊕ m.turnPos H

def expandBlock (p : Fin m.positions) : List (m.expandPos H) :=
  [.inl p] ++ if h : m.crosses H p then [.inr ⟨p,h⟩] else []

def expandVertex : (Fin m.edges ⊕ Fin m.vertices) × Bool → Fin m.vertices × Bool
  | (.inl e,b) => (m.X.vertex (e,b),decide (m.X.label (e,b) ∈ H))
  | (.inr v,b) => (v,!b)

def expandLabel : (Fin m.edges ⊕ Fin m.vertices) × Bool → (Fin m.letters ⊕ Unit) × Bool
  | (.inl e,b) => (.inl (m.X.letter (m.X.label (e,b))),(m.X.direction (m.X.label (e,b))).2)
  | (.inr _,b) => (.inr (),b)

def expandStart : m.expandPos H → (Fin m.letters ⊕ Unit) × Bool
  | .inl p => (.inl (m.X.letter (m.W.start p)),(m.X.direction (m.W.start p)).2)
  | .inr p => (.inr (),decide (m.W.start p.val ∈ H))

def expandEnds : m.expandPos H → ℕ → (Fin m.edges ⊕ Fin m.vertices) × Bool
  | .inl p,t => (.inl (m.disks.endAt p t).1,(m.disks.endAt p t).2)
  | .inr p,t => (.inr (m.X.vertex (m.disks.endAt p.val t)),decide (m.W.start p.val ∈ H))

def expandOwner : m.expandPos H → Fin m.faces
  | .inl p => m.X.owner p
  | .inr p => m.X.owner p.val

end WhiteheadDirect.Model
