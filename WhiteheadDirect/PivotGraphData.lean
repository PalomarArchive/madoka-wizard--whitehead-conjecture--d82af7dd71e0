import WhiteheadDirect.PivotExpandData
import WhiteheadDirect.GraphDrop
import WhiteheadDirect.Matching

/-!
# Edges and vertices of the two projections of a pivot

For the old projection forget the side at each vertex. For the new
projection take the quotient identifying both ends of each old edge
labelled by the pivot letter. The vertex type is independent of the
proof that the contracted edges form a matching.
-/

open Set
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

abbrev pivotE :=
  {e : Fin m.edges // m.X.letter (m.X.label (e,true)) ≠ m.X.letter i} ⊕ Fin m.vertices

def includeE : m.pivotE i → Fin m.edges ⊕ Fin m.vertices :=
  Sum.map Subtype.val id

def oldR : Set (Fin m.edges ⊕ Fin m.vertices) :=
  { e | match e with
    | .inl _ => False
    | .inr _ => True }

def pivotR : Set (Fin m.edges ⊕ Fin m.vertices) :=
  { a | match a with
    | .inl e => m.X.letter (m.X.label (e,true)) = m.X.letter i
    | .inr _ => False }

def pivotRel (x y : Fin m.vertices × Bool) : Prop :=
  x = y ∨ ∃ e : m.pivotR i, ∃ b c : Bool, m.expandVertex H (e.val,b) = x ∧
    m.expandVertex H (e.val,c) = y

def pivotV : Type := Quot (m.pivotRel i H)

def pivotPoint : Fin m.vertices × Bool → m.pivotV i H := Quot.mk _

theorem pivotPoint_onto : Function.Surjective (m.pivotPoint i H) := by
  intro x
  exact Quot.inductionOn x (fun y => ⟨y,rfl⟩)

instance : Finite (m.pivotV i H) := Finite.of_surjective _ (m.pivotPoint_onto i H)

def pivotVertex (a : m.pivotE i × Bool) : m.pivotV i H :=
  m.pivotPoint i H (m.expandVertex H (m.includeE i a.1,a.2))

end WhiteheadDirect.Model
