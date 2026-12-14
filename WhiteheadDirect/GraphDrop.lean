import WhiteheadDirect.GraphSpaceGlue

/-!
# Collapsing disjoint edges on a parametrized graph

The vertex map identifies exactly the ends of the dropped edges.
Every surviving closed edge maps with its full original parameter.
-/

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u u'

variable {V E V' E' : Type}

structure GraphDrop (v : E × Bool → V) (w : E' × Bool → V') where
  R : Set E
  point : V → V'
  edge : {e // e ∉ R} ≃ E'
  onto : Function.Surjective point
  same : ∀ a b, point a = point b ↔ a = b ∨
    ∃ e : R, ∃ i j : Bool, v (e.val,i) = a ∧ v (e.val,j) = b
  ends : ∀ e : {e // e ∉ R}, ∀ b : Bool, point (v (e.val,b)) = w (edge e,b)
  matching : Set.InjOn v {a : E × Bool | a.1 ∈ R}

namespace GraphDrop

variable {v : E × Bool → V} {w : E' × Bool → V'} (D : GraphDrop v w)
    (G : GraphSpace.{u} V E v) (F : GraphSpace.{u'} V' E' w)

structure Map where
  f : C(G.space,F.space)
  onto : Function.Surjective f
  vertices : ∀ i, f (G.point i) = F.point (D.point i)
  erase : ∀ e : D.R, ∀ t, f (G.path e.val t) = F.point (D.point (v (e.val,true)))
  keep : ∀ e : {e // e ∉ D.R}, ∀ t, f (G.path e.val t) = F.path (D.edge e) t
  fibres : ∀ x y, f x = f y ↔ x = y ∨
    ∃ e : D.R, (∃ t, G.path e.val t = x) ∧ (∃ t, G.path e.val t = y)

theorem erased_ends (e : D.R) (b : Bool) :
    D.point (v (e.val,true)) = D.point (v (e.val,b)) :=
  (D.same _ _).mpr (.inr ⟨e,true,b,rfl,rfl⟩)

/-- An endpoint of a contracted edge is identified only with an endpoint
of the very same edge. -/
theorem same_end (e : D.R) (a : V)
    (h : D.point (v (e.val,true)) = D.point a) : ∃ b : Bool, v (e.val,b) = a := by
  rcases (D.same _ _).mp h with h|⟨d,i,j,hi,hj⟩
  · exact ⟨true,h⟩
  have eq : (d.val,i) = (e.val,true) := D.matching d.property e.property hi
  obtain rfl : d = e := Subtype.ext (congrArg Prod.fst eq)
  exact ⟨j,hj⟩

private theorem point_on (e : D.R) (b : Bool) :
    ∃ t, G.path e.val t = G.point (v (e.val,b)) := by
  cases b
  · exact ⟨1,G.one _⟩
  · exact ⟨0,G.zero _⟩

private theorem parts (x : G.space) :
    (∃ i, G.point i = x) ∨ (∃ e : D.R, ∃ t, G.path e.val t = x) ∨
    ∃ e : {e // e ∉ D.R}, ∃ t, ¬ (t = 0 ∨ t = 1) ∧ G.path e.val t = x := by
  rcases G.cover x with hx|⟨e,t,rfl⟩
  · exact .inl hx
  by_cases he : e ∈ D.R
  · exact .inr (.inl ⟨⟨e,he⟩,t,rfl⟩)
  by_cases ht : t = 0 ∨ t = 1
  · rcases ht with rfl|rfl
    · exact .inl ⟨_,(G.zero e).symm⟩
    · exact .inl ⟨_,(G.one e).symm⟩
  exact .inr (.inr ⟨⟨e,he⟩,t,ht,rfl⟩)

section Fibres

variable (f : C(G.space,F.space))
  (vertices : ∀ i, f (G.point i) = F.point (D.point i))
  (erase : ∀ e : D.R, ∀ t, f (G.path e.val t) = F.point (D.point (v (e.val,true))))
  (keep : ∀ e : {e // e ∉ D.R}, ∀ t, f (G.path e.val t) = F.path (D.edge e) t)

include vertices erase keep

private theorem erased_fibre (e : D.R) (x : G.space)
    (h : F.point (D.point (v (e.val,true))) = f x) : ∃ t, G.path e.val t = x := by
  rcases D.parts G x with ⟨i,rfl⟩|⟨d,t,rfl⟩|⟨d,t,ht,rfl⟩
  · rw [vertices] at h
    obtain ⟨b,rfl⟩ := D.same_end e i (F.pinj h)
    exact D.point_on G e b
  · rw [erase] at h
    obtain ⟨b,hb⟩ := D.same_end e _ (F.pinj h)
    have eq : (e.val,b) = (d.val,true) := D.matching e.property d.property hb
    obtain rfl : e = d := Subtype.ext (congrArg Prod.fst eq)
    exact ⟨t,rfl⟩
  · rw [keep] at h
    exact (ht (F.away _ t _ h.symm)).elim

private theorem kept_fibre (e : {e // e ∉ D.R}) (s : I) (hs : ¬ (s = 0 ∨ s = 1))
    (x : G.space) (h : F.path (D.edge e) s = f x) : G.path e.val s = x := by
  rcases D.parts G x with ⟨i,rfl⟩|⟨d,t,rfl⟩|⟨d,t,_,rfl⟩
  · rw [vertices] at h
    exact (hs (F.away _ s _ h)).elim
  · rw [erase] at h
    exact (hs (F.away _ s _ h)).elim
  · rw [keep] at h
    obtain ⟨he,rfl⟩ := F.disj _ _ s t (fun h => hs (.inl h)) (fun h => hs (.inr h)) h
    rw [D.edge.injective he]

private theorem fibre_rule (x y : G.space) :
    f x = f y ↔ x = y ∨
      ∃ e : D.R, (∃ t, G.path e.val t = x) ∧ (∃ t, G.path e.val t = y) := by
  constructor
  · intro h
    rcases D.parts G x with ⟨a,rfl⟩|⟨e,s,rfl⟩|⟨e,s,hs,rfl⟩
    · rcases D.parts G y with ⟨b,rfl⟩|⟨d,t,rfl⟩|⟨d,t,ht,rfl⟩
      · rw [vertices,vertices] at h
        rcases (D.same _ _).mp (F.pinj h) with rfl|⟨e,i,j,rfl,rfl⟩
        · exact .inl rfl
        · exact .inr ⟨e,D.point_on G e i,D.point_on G e j⟩
      · rw [erase] at h
        exact .inr ⟨d,D.erased_fibre G F f vertices erase keep d _ h.symm,⟨t,rfl⟩⟩
      · rw [keep] at h
        exact .inl (D.kept_fibre G F f vertices erase keep d t ht _ h.symm).symm
    · rw [erase] at h
      exact .inr ⟨e,⟨s,rfl⟩,D.erased_fibre G F f vertices erase keep e _ h⟩
    · rw [keep] at h
      exact .inl (D.kept_fibre G F f vertices erase keep e s hs _ h)
  · rintro (rfl|⟨e,⟨s,rfl⟩,⟨t,rfl⟩⟩)
    · rfl
    · exact (erase e s).trans (erase e t).symm

end Fibres

theorem map [Finite E] [Finite V] : Nonempty (D.Map G F) := by
  classical
  let q (e : E) : C(I,F.space) :=
    if h : e ∈ D.R then ContinuousMap.const _ (F.point (D.point (v (e,true))))
    else F.path (D.edge ⟨e,h⟩)
  have zero (e : E) : q e 0 = F.point (D.point (v (e,true))) := by
    by_cases h : e ∈ D.R
    · unfold q
      rw [dif_pos h]
      rfl
    · unfold q
      rw [dif_neg h,F.zero,← D.ends]
  have one (e : E) : q e 1 = F.point (D.point (v (e,false))) := by
    by_cases h : e ∈ D.R
    · unfold q
      rw [dif_pos h]
      exact congrArg F.point (D.erased_ends ⟨e,h⟩ false)
    · unfold q
      rw [dif_neg h,F.one,← D.ends]
  obtain ⟨f,vertices,path⟩ := G.glue (fun i => F.point (D.point i)) q zero one
  have erase (e : D.R) (t : I) :
      f (G.path e.val t) = F.point (D.point (v (e.val,true))) := by
    rw [path]
    unfold q
    rw [dif_pos e.property]
    rfl
  have keep (e : {e // e ∉ D.R}) (t : I) :
      f (G.path e.val t) = F.path (D.edge e) t := by
    rw [path]
    unfold q
    rw [dif_neg e.property]
  refine ⟨⟨f,?_,vertices,erase,keep,D.fibre_rule G F f vertices erase keep⟩⟩
  intro y
  rcases F.cover y with ⟨j,rfl⟩|⟨e,t,rfl⟩
  · obtain ⟨i,rfl⟩ := D.onto j
    exact ⟨_,vertices i⟩
  · obtain ⟨d,rfl⟩ := D.edge.surjective e
    exact ⟨_,keep d t⟩

end GraphDrop
end WhiteheadDirect
