module

public import CyclicTowers.Presentation

/-!
# Words for an oriented triangle and the vertex incidence of paths

The path product convention places the first edge on the right.
-/

@[expose] public section

namespace WhiteheadDirect

noncomputable section

variable {V E F : Type*}

def triangle (x y z : F → E) (j : F) : FreeGroup E :=
  (FreeGroup.of (z j))⁻¹ * (FreeGroup.of (y j) * FreeGroup.of (x j))

def incidence (a b : E → V) : FreeGroup E →* Multiplicative (V →₀ ℤ) :=
  FreeGroup.lift fun e =>
    Multiplicative.ofAdd (Finsupp.single (b e) 1 - Finsupp.single (a e) 1)

end
end WhiteheadDirect
