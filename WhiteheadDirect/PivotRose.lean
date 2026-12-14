import WhiteheadDirect.PivotBaseVertex
import WhiteheadDirect.GraphDrop
import WhiteheadDirect.BouquetGraph

/-!
# The two projections from the expanded target graph

One projection contracts the joining edge. The other contracts the
pivot edge, keeping the joining edge in the pivot letter's slot.
Both contracted edges have opposite vertices at their ends.
-/

open Set CyclicTowers.Counting
noncomputable section
namespace WhiteheadDirect.Model
universe u

private def collapsePair {A B : Type} (v : A × Bool → Bool) (a : A)
    (ends : Function.Bijective (fun b => v (a,b)))
    (edge : {e // e ∉ ({a} : Set A)} ≃ B) :
    GraphDrop v (fun _ : B × Bool => ()) where
  R := {a}
  point _ := ()
  edge := edge
  onto _ := ⟨true,rfl⟩
  same := by
    intro x y
    obtain ⟨b,hb⟩ := ends.surjective x
    obtain ⟨c,hc⟩ := ends.surjective y
    exact ⟨fun _ => .inr ⟨⟨a,rfl⟩,b,c,hb,hc⟩,fun _ => rfl⟩
  ends _ _ := rfl
  matching := by
    rintro ⟨e,b⟩ he ⟨f,c⟩ hf h
    change e = a at he
    change f = a at hf
    subst e f
    exact Prod.ext rfl (ends.injective h)

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

private def oldBaseEdges :
    {e // e ∉ ({.inr ()} : Set (Fin m.letters ⊕ Unit))} ≃ Fin m.letters where
  toFun := by
    rintro ⟨l|⟨⟩,h⟩
    · exact l
    · exact (h rfl).elim
  invFun l := ⟨.inl l,by simp⟩
  left_inv := by
    rintro ⟨l|⟨⟩,h⟩
    · rfl
    · exact (h rfl).elim
  right_inv _ := rfl

private def newBaseEdges :
    {e // e ∉ ({.inl (m.X.letter i)} : Set (Fin m.letters ⊕ Unit))} ≃ Fin m.letters where
  toFun e := Sum.elim id (fun _ => m.X.letter i) e.val
  invFun l :=
    if h : l = m.X.letter i then ⟨.inr (),by simp⟩ else ⟨.inl l,by simpa using h⟩
  left_inv := by
    rintro ⟨l|⟨⟩,h⟩
    · have ne : l ≠ m.X.letter i := by simpa using h
      simp [ne]
    · simp
  right_inv := by
    intro l
    by_cases h : l = m.X.letter i <;> simp [h]

def baseOld : GraphDrop (m.baseVertex H) (fun _ : Fin m.letters × Bool => ()) :=
  collapsePair (m.baseVertex H) (.inr ()) (by
    refine (fun h => ⟨Finite.injective_iff_surjective.mpr h,h⟩) ?_
    intro b
    exact ⟨!b,Bool.not_not b⟩) m.oldBaseEdges

variable (hi : i ∈ H) (ho : m.X.opp i ∉ H)

include hi ho in
theorem pivot_ends :
    Function.Bijective (fun b : Bool => m.baseVertex H (.inl (m.X.letter i),b)) := by
  refine (fun h => ⟨Finite.injective_iff_surjective.mpr h,h⟩) ?_
  intro b
  cases b
  · refine ⟨!(m.X.direction i).2,?_⟩
    change decide (m.X.opp i ∈ H) = false
    exact decide_eq_false ho
  · refine ⟨(m.X.direction i).2,?_⟩
    simp [baseVertex,Diagram.letter,hi]

def baseNew (hi : i ∈ H) (ho : m.X.opp i ∉ H) :
    GraphDrop (m.baseVertex H) (fun _ : Fin m.letters × Bool => ()) :=
  collapsePair (m.baseVertex H) (.inl (m.X.letter i))
    (m.pivot_ends i H hi ho) (m.newBaseEdges i)

@[simp] theorem baseOld_mem_inl (l : Fin m.letters) :
    Sum.inl l ∉ (m.baseOld H).R := by
  change Sum.inl l ≠ (Sum.inr () : Fin m.letters ⊕ Unit)
  simp

@[simp] theorem baseOld_mem_inr (j : Unit) : Sum.inr j ∈ (m.baseOld H).R := rfl

@[simp] theorem baseOld_edge (l : Fin m.letters) (h : Sum.inl l ∉ (m.baseOld H).R) :
    (m.baseOld H).edge ⟨.inl l,h⟩ = l := rfl

@[simp] theorem baseNew_mem_inl (l : Fin m.letters) :
    Sum.inl l ∈ (m.baseNew i H hi ho).R ↔ l = m.X.letter i :=
  ⟨fun h => Sum.inl.inj h,fun h => congrArg Sum.inl h⟩

@[simp] theorem baseNew_mem_inr (j : Unit) :
    Sum.inr j ∉ (m.baseNew i H hi ho).R := by
  change Sum.inr j ≠ (Sum.inl (m.X.letter i) : Fin m.letters ⊕ Unit)
  simp

@[simp] theorem baseNew_edge_inl (l : Fin m.letters)
    (h : Sum.inl l ∉ (m.baseNew i H hi ho).R) :
    (m.baseNew i H hi ho).edge ⟨.inl l,h⟩ = l := rfl

@[simp] theorem baseNew_edge_inr (j : Unit) (h : Sum.inr j ∉ (m.baseNew i H hi ho).R) :
    (m.baseNew i H hi ho).edge ⟨.inr j,h⟩ = m.X.letter i := rfl

end WhiteheadDirect.Model
