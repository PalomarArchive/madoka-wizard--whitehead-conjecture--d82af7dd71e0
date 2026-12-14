module

public import WhiteheadDirect.PivotTurn

/-!
# Positions in the word of a pivot move

Multiplication reads paths in reverse order. Thus an old position
contributes its retained letter followed in the product by the
connecting edge for the turn immediately before that position.
Either contribution may be absent.
-/

@[expose] public section

namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

abbrev turnPos := {p : Fin m.positions // m.crosses H p}

abbrev pivotPos :=
  {p : Fin m.positions // m.X.letter (m.W.start p) ≠ m.X.letter i} ⊕ m.turnPos H

def pivotBlock (p : Fin m.positions) : List (m.pivotPos i H) :=
  (if h : m.X.letter (m.W.start p) ≠ m.X.letter i then [.inl ⟨p,h⟩] else []) ++
    (if h : m.crosses H p then [.inr ⟨p,h⟩] else [])

def pivotStart : m.pivotPos i H → Fin m.letters × Bool
  | .inl p => m.X.direction (m.W.start p.val)
  | .inr p => m.X.direction (if m.W.start p.val ∈ H then i else m.X.opp i)

end WhiteheadDirect.Model
