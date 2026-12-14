module

public import WhiteheadDirect.TriangleWord
public import WhiteheadDirect.Geometry

/-!
# Edges and faces of a possibly infinite open cover

The cover need not be finite. The index types of its presentation
live in the same universe as the vertices.
-/
@[expose] public section

open Set Topology
namespace WhiteheadDirect.Mesh
universe u

variable {X J : Type*} [LinearOrder J] (U : J → Set X)

abbrev E := {e : J × J // e.1 < e.2 ∧ (U e.1 ∩ U e.2).Nonempty}
abbrev F := {t : J × J × J // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
  (U t.1 ∩ U t.2.1 ∩ U t.2.2).Nonempty}

def a (e : E U) := e.val.1
def b (e : E U) := e.val.2

def ab (t : F U) : E U :=
  ⟨(t.val.1,t.val.2.1),t.property.1,by
    obtain ⟨x,h,_⟩ := t.property.2.2
    exact ⟨x,h⟩⟩

def bc (t : F U) : E U :=
  ⟨(t.val.2.1,t.val.2.2),t.property.2.1,by
    obtain ⟨x,⟨_,h⟩,k⟩ := t.property.2.2
    exact ⟨x,h,k⟩⟩

def ac (t : F U) : E U :=
  ⟨(t.val.1,t.val.2.2),t.property.1.trans t.property.2.1,by
    obtain ⟨x,⟨h,_⟩,k⟩ := t.property.2.2
    exact ⟨x,h,k⟩⟩

def rel := triangle (ab U) (bc U) (ac U)

omit [LinearOrder J] in
def OrderThree (U : J → Set X) : Prop :=
  ∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
    i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l

end WhiteheadDirect.Mesh
