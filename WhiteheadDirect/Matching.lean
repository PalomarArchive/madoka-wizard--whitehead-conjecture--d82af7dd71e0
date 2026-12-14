import CyclicTowers.Components

/-!
# Matching after the vertex split, and edges requiring two names

Both arguments keep the two ends of a loop distinct. At a pivot we first
replace each source vertex by two vertices. We prove that the endpoints
of all edges to be contracted inject into this new vertex set, and that
the resulting graph of these edges has no cycles. In the later letter
split we identify the set of mixed ends with the actual set of edges
that need a parallel copy.
-/

open Finset CyclicTowers.Counting

namespace WhiteheadDirect

variable {D A V E J P : Type*} (X : Diagram D A V E J P)

theorem opposite_ne (i : D) : X.opp i ≠ i := by
  intro he
  have hb := congrArg (fun x => (X.direction x).2) he
  simp [Diagram.opp] at hb

/-- An edge to be contracted is marked by the direction of one end,
regardless of the arbitrary orientation chosen for the source edge. -/
def PivotEdge (i : D) (e : E) : Prop := ∃ b, X.label (e,b) = i

variable (consistent : ∀ (e : E) (b : Bool), X.label (e,!b) = X.opp (X.label (e,b)))

include consistent in
theorem pivot_label {i : D} {e : E} (h : PivotEdge X i e) (b : Bool) :
    X.label (e,b) = i ∨ X.label (e,b) = X.opp i := by
  obtain ⟨c,hc⟩ := h
  by_cases he : b = c
  · exact .inl (he.symm ▸ hc)
  · have hb : b = !c := by
      cases b <;> cases c <;> first | rfl | exact False.elim (he rfl)
    right
    rw [hb,consistent,hc]

include consistent in
theorem label_end_unique {e : E} {b c : Bool} (he : X.label (e,b) = X.label (e,c)) :
    b = c := by
  by_contra hn
  have hb : b = !c := by
    cases b <;> cases c <;> first | rfl | exact False.elim (hn rfl)
  rw [hb,consistent] at he
  exact opposite_ne X _ he

variable [DecidableEq D]

/-- The two copies of a vertex are distinguished by membership in H. -/
def splitEnd (H : Finset D) (u : E × Bool) : V × Bool :=
  (X.vertex u, decide (X.label u ∈ H))

/-- Injectivity on all ends simultaneously rules out loops and parallel
edges even before passing to the associated simple graph. -/
def Matching (i : D) (H : Finset D) : Prop :=
  Set.InjOn (splitEnd X H) {u | PivotEdge X i u.1}

include consistent in
theorem matching (local_inj : X.LocallyInjective) {i : D} {H : Finset D}
    (hi : i ∈ H) (ho : X.opp i ∉ H) : Matching X i H := by
  rintro ⟨e,b⟩ he ⟨f,c⟩ hf eq
  apply local_inj _ _ (congrArg Prod.fst eq)
  have sides := congrArg Prod.snd eq
  change decide (X.label (e,b) ∈ H) = decide (X.label (f,c) ∈ H) at sides
  rcases pivot_label X consistent (e := e) (i := i) he b with hb|hb <;>
    rcases pivot_label X consistent (e := f) (i := i) hf c with hc|hc <;>
    simp [hb,hc,hi,ho] at sides ⊢

namespace Matching

variable {X} {i : D} {H : Finset D} (h : Matching X i H)

include h in
theorem loopless {e : E} (he : PivotEdge X i e) (b : Bool) :
    splitEnd X H (e,b) ≠ splitEnd X H (e,!b) := by
  intro eq
  have bad : (e,b) = (e,!b) := h he he eq
  have := congrArg Prod.snd bad.symm
  simp at this

include h in
theorem same_edge {e f : E} {b c : Bool} (he : PivotEdge X i e) (hf : PivotEdge X i f)
    (eq : splitEnd X H (e,b) = splitEnd X H (f,c)) : e = f :=
  congrArg Prod.fst (h he hf eq)

/-- Adjacency uses just the pivot edges, and uses the new endpoints. -/
def graph : SimpleGraph (V × Bool) where
  Adj x y := ∃ e, PivotEdge X i e ∧ ∃ b,
    splitEnd X H (e,b) = x ∧ splitEnd X H (e,!b) = y
  symm := by
    constructor
    rintro x y ⟨e,he,b,rfl,rfl⟩
    exact ⟨e,he,!b,rfl,by rw [Bool.not_not]⟩
  loopless := by
    constructor
    rintro x ⟨e,he,b,rfl,eq⟩
    exact h.loopless he b eq.symm

theorem unique_neighbor {x y z : V × Bool} (hy : h.graph.Adj x y) (hz : h.graph.Adj x z) :
    y = z := by
  obtain ⟨e,he,b,rfl,rfl⟩ := hy
  obtain ⟨f,hf,c,eq,rfl⟩ := hz
  have same : (f,c) = (e,b) := h hf he eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  rfl

/-- The subgraph contracted in the pivot move is a forest. Any walk
of length at least two must immediately traverse its first edge twice. -/
theorem forest {x : V × Bool} (w : h.graph.Walk x x) : ¬ w.IsCycle := by
  intro cycle
  cases w with
  | nil => exact cycle.isCircuit.ne_nil rfl
  | cons hv w =>
    cases w with
    | nil => exact hv.ne rfl
    | cons hw r =>
      have rev := h.unique_neighbor hv.symm hw
      have nop := (SimpleGraph.Walk.isTrail_cons hv _).mp cycle.isCircuit.isTrail
      apply nop.2
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons.mpr (.inl (Sym2.eq_iff.mpr (.inr ⟨rev,rfl⟩)))

end Matching

variable [DecidableEq P] [Fintype E] [DecidableEq E]

/-- Edges requiring a parallel copy, indexed by source edges. -/
def mixedEdges (i : D) (S : Finset P) : Finset E :=
  (X.mixed i S).image Prod.fst

/-- Some position assigned this name is realized on the given edge. -/
def NeedsName (i : D) (S : Finset P) (e : E) : Prop :=
  ∃ b, X.label (e,b) = i ∧ ∃ p ∈ S, (e,b) ∈ X.flags i p

include consistent in
/-- Even if the two names were detected independently, consistency of
the two directed labels forces their witnessing ends to agree. -/
theorem mem_mixedEdges (i : D) (S : Finset P) (e : E) :
    e ∈ mixedEdges X i S ↔
      NeedsName X i S e ∧ NeedsName X i (X.occ (X.letter i) \ S) e := by
  constructor
  · intro he
    obtain ⟨⟨f,b⟩,hf,rfl⟩ := mem_image.mp he
    obtain ⟨hi,left,right⟩ := (mem_filter.mp hf).2
    exact ⟨⟨b,hi,left⟩,⟨b,hi,right⟩⟩
  · rintro ⟨⟨b,hb,left⟩,⟨c,hc,right⟩⟩
    obtain rfl := label_end_unique X consistent (hb.trans hc.symm)
    exact mem_image.mpr ⟨(e,_),mem_filter.mpr ⟨mem_univ _,hb,left,right⟩,rfl⟩

include consistent in
theorem mixed_injective (i : D) (S : Finset P) :
    Set.InjOn Prod.fst (↑(X.mixed i S) : Set (E × Bool)) := by
  rintro ⟨e,b⟩ he ⟨f,c⟩ hf eq
  change e = f at eq
  subst f
  have labels := (mem_filter.mp he).2.1.trans (mem_filter.mp hf).2.1.symm
  exact Prod.ext rfl (label_end_unique X consistent labels)

noncomputable def mixedEquiv (i : D) (S : Finset P) :
    ↥(X.mixed i S) ≃ ↥(mixedEdges X i S) := by
  let f : ↥(X.mixed i S) → ↥(mixedEdges X i S) :=
    fun u => ⟨u.val.1,mem_image.mpr ⟨u.val,u.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v eq
    exact Subtype.ext (mixed_injective X consistent i S u.property v.property
      (congrArg Subtype.val eq))
  · rintro ⟨e,he⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact ⟨⟨u,hu⟩,rfl⟩

include consistent in
theorem mixed_card (i : D) (S : Finset P) :
    (mixedEdges X i S).card = (X.mixed i S).card :=
  card_image_of_injOn (mixed_injective X consistent i S)

end WhiteheadDirect
