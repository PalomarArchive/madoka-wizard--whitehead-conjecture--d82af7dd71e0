module

public import WhiteheadDirect.Nerve

/-!
# Edges and faces of a coloured nerve

Order the vertices of each simplex by colour. Vertices of a simplex
have distinct colours, so the colour map on each triangle respects
the orientation of all three edges. Its image determines which
target letters and faces occur.
-/

@[expose] public section

open Set
namespace WhiteheadDirect.Nerve

variable {X Y : Type*} {I B : Type} [LinearOrder B]
    (V : I → Set X) (U : B → Set Y) (φ : I → B)

abbrev Edge := {e : I × I // φ e.1 < φ e.2 ∧ (V e.1 ∩ V e.2).Nonempty}

abbrev Face := {a : I × I × I // φ a.1 < φ a.2.1 ∧ φ a.2.1 < φ a.2.2 ∧
  (V a.1 ∩ V a.2.1 ∩ V a.2.2).Nonempty}

structure Coloring : Prop where
  distinct : ∀ i j x, x ∈ V i → x ∈ V j → φ i = φ j → i = j
  refines : ∀ x, ∃ y, ∀ i, x ∈ V i → y ∈ U (φ i)

variable {V U φ}

namespace Face
variable (a : Face V φ)

def ab : Edge V φ :=
  ⟨(a.val.1,a.val.2.1),a.property.1,by
    obtain ⟨x,h,_⟩ := a.property.2.2
    exact ⟨x,h⟩⟩

def bc : Edge V φ :=
  ⟨(a.val.2.1,a.val.2.2),a.property.2.1,by
    obtain ⟨x,⟨_,h⟩,k⟩ := a.property.2.2
    exact ⟨x,h,k⟩⟩

def ac : Edge V φ :=
  ⟨(a.val.1,a.val.2.2),a.property.1.trans a.property.2.1,by
    obtain ⟨x,⟨h,_⟩,k⟩ := a.property.2.2
    exact ⟨x,h,k⟩⟩

end Face

namespace Coloring
variable (C : Coloring V U φ)

def edge (e : Edge V φ) : Edge U id :=
  ⟨(φ e.val.1,φ e.val.2),e.property.1,by
    obtain ⟨x,h,k⟩ := e.property.2
    obtain ⟨y,hy⟩ := C.refines x
    exact ⟨y,hy _ h,hy _ k⟩⟩

def face (a : Face V φ) : Face U id :=
  ⟨(φ a.val.1,φ a.val.2.1,φ a.val.2.2),a.property.1,a.property.2.1,by
    obtain ⟨x,⟨h,k⟩,l⟩ := a.property.2.2
    obtain ⟨y,hy⟩ := C.refines x
    exact ⟨y,⟨hy _ h,hy _ k⟩,hy _ l⟩⟩

abbrev L := ↥(Set.range C.edge)
abbrev J := ↥(Set.range C.face)

def name (e : Edge V φ) : C.L := ⟨C.edge e,e,rfl⟩
def image (a : Face V φ) : C.J := ⟨C.face a,a,rfl⟩

theorem name_onto : Function.Surjective C.name := by
  rintro ⟨_,e,rfl⟩
  exact ⟨e,rfl⟩

theorem image_onto : Function.Surjective C.image := by
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

@[simp] theorem edge_ab (a : Face V φ) : C.edge a.ab = (C.face a).ab := rfl
@[simp] theorem edge_bc (a : Face V φ) : C.edge a.bc = (C.face a).bc := rfl
@[simp] theorem edge_ac (a : Face V φ) : C.edge a.ac = (C.face a).ac := rfl

end Coloring
end WhiteheadDirect.Nerve
