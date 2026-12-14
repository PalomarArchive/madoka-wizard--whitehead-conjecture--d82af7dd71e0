import WhiteheadDirect.PivotGraphData

/-!
# The two graph collapses in a pivot

Forgetting the side contracts the new joining edges. In the other
projection we keep these edges and contract the old pivot edges.
Injectivity on their ends makes the stated endpoint relation transitive,
so the quotient has no further vertex identifications.
-/

open Set
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

def oldEdges : {e // e ∉ m.oldR} ≃ Fin m.edges where
  toFun := by
    rintro ⟨e|j,h⟩
    · exact e
    · exact (h trivial).elim
  invFun e := ⟨.inl e,fun h => h.elim⟩
  left_inv := by
    rintro ⟨e|j,h⟩
    · rfl
    · exact (h trivial).elim
  right_inv _ := rfl

def oldDrop : GraphDrop (m.expandVertex H) m.X.vertex where
  R := m.oldR
  point := Prod.fst
  edge := m.oldEdges
  onto j := ⟨(j,false),rfl⟩
  same := by
    rintro ⟨a,b⟩ ⟨x,y⟩
    constructor
    · intro he
      change a = x at he
      subst x
      exact .inr ⟨⟨.inr a,trivial⟩,!b,!y,by simp [expandVertex],by simp [expandVertex]⟩
    · rintro (he|⟨⟨e|j,h⟩,s,t,hs,ht⟩)
      · exact congrArg Prod.fst he
      · exact False.elim h
      · exact (show j = a from congrArg Prod.fst hs).symm.trans
          (show j = x from congrArg Prod.fst ht)
  ends := by
    rintro ⟨e|j,h⟩ b
    · rfl
    · exact (h trivial).elim
  matching := by
    rintro ⟨e|a,b⟩ h ⟨f|j,c⟩ k he
    · exact False.elim h
    · exact False.elim h
    · exact False.elim k
    · change (a,!b) = (j,!c) at he
      obtain ⟨rfl,hbc⟩ := Prod.mk.inj he
      have hb : b = c := by simpa using congrArg Bool.not hbc
      rw [hb]

theorem oldDrop_keep (e : Fin m.edges) :
    ∃ h, (m.oldDrop H).edge ⟨.inl e,h⟩ = e :=
  ⟨fun h => h.elim,rfl⟩

theorem includeE_keep (e : m.pivotE i) : m.includeE i e ∉ m.pivotR i := by
  rcases e with e|j
  · exact e.property
  · exact fun h => h.elim

def pivotEdges : {e // e ∉ m.pivotR i} ≃ m.pivotE i where
  toFun := by
    rintro ⟨e|j,h⟩
    · exact .inl ⟨e,h⟩
    · exact .inr j
  invFun e := ⟨m.includeE i e,m.includeE_keep i e⟩
  left_inv := by rintro ⟨e|j,h⟩ <;> rfl
  right_inv := by rintro (⟨e,h⟩|j) <;> rfl

theorem pivot_edge (e : Fin m.edges) (he : Sum.inl e ∈ m.pivotR i) : PivotEdge m.X i e := by
  change m.X.letter (m.X.label (e,true)) = m.X.letter i at he
  rcases m.X.same_or_opposite he.symm with h|h
  · exact ⟨true,h.symm⟩
  · exact ⟨false,(m.disks.consistent e true).trans h.symm⟩

variable (matchEdges : Matching m.X i H)

include matchEdges in
theorem pivot_matching :
    Set.InjOn (m.expandVertex H) {a | a.1 ∈ m.pivotR i} := by
  rintro ⟨e|a,b⟩ h ⟨f|j,c⟩ k he
  · have eq : (e,b) = (f,c) :=
      matchEdges (m.pivot_edge i e h) (m.pivot_edge i f k) he
    exact congrArg (fun z => (Sum.inl z.1,z.2)) eq
  · exact False.elim k
  · exact False.elim h
  · exact False.elim h

include matchEdges in
theorem pivot_equiv : Equivalence (m.pivotRel i H) where
  refl _ := .inl rfl
  symm := by
    rintro x y (rfl|⟨e,b,c,rfl,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨e,c,b,rfl,rfl⟩
  trans := by
    rintro x y z (rfl|⟨e,b,c,rfl,rfl⟩) hz
    · exact hz
    rcases hz with rfl|⟨d,k,l,hk,rfl⟩
    · exact .inr ⟨e,b,c,rfl,rfl⟩
    have eq : (d.val,k) = (e.val,c) := m.pivot_matching i H matchEdges d.property e.property hk
    obtain rfl : d = e := Subtype.ext (congrArg Prod.fst eq)
    exact .inr ⟨d,b,l,rfl,rfl⟩

include matchEdges in
theorem pivot_same (a b : Fin m.vertices × Bool) :
    m.pivotPoint i H a = m.pivotPoint i H b ↔ m.pivotRel i H a b := by
  let s : Setoid (Fin m.vertices × Bool) := ⟨m.pivotRel i H,m.pivot_equiv i H matchEdges⟩
  exact @Quotient.eq _ s a b

def pivotDrop (matchEdges : Matching m.X i H) :
    GraphDrop (m.expandVertex H) (m.pivotVertex i H) where
  R := m.pivotR i
  point := m.pivotPoint i H
  edge := m.pivotEdges i
  onto := m.pivotPoint_onto i H
  same := m.pivot_same i H matchEdges
  ends := by rintro ⟨e|j,h⟩ b <;> rfl
  matching := m.pivot_matching i H matchEdges

theorem pivotDrop_keep (e : m.pivotE i) :
    ∃ h, (m.pivotDrop i H matchEdges).edge ⟨m.includeE i e,h⟩ = e :=
  ⟨m.includeE_keep i e,(m.pivotEdges i).apply_symm_apply e⟩

end WhiteheadDirect.Model
