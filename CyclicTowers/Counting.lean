import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open Finset

/-!
Adapted from CyclicTowers.Counting. The length / distinct letter comparison
is now established in WhiteheadDirect.Complexity.

The labels on the two ends of each source edge are recorded *separately*, so loops
are counted twice. The hypotheses referring to topology are exposed rather than
claimed as theorems. In particular `NoImprovingSplit` expresses minimality for
the split operation.
-/

namespace CyclicTowers.Counting

variable {D A V E J P : Type*}

/-- A common order is used at every level and on every component. -/
def IsBipolar (M : ℕ) (rank : D → ℕ) (comps : ℕ → Finset (Finset D))
    (Adj : ℕ → D → D → Prop) : Prop :=
  ∀ d ∈ Icc 1 M, ∀ C ∈ comps d, ∀ i ∈ C,
    ((∃ j ∈ C, rank j < rank i) ∧ (∃ k ∈ C, rank i < rank k)) →
    ((∃ j, Adj d i j ∧ rank j < rank i) ∧ (∃ k, Adj d i k ∧ rank i < rank k))

/-- The non-extreme elements of a finite set. -/
def middle (rank : D → ℕ) (s : Finset D) : Finset D :=
  s.filter fun i => (∃ j ∈ s, rank j < rank i) ∧ (∃ k ∈ s, rank i < rank k)

@[simp] theorem mem_middle {rank : D → ℕ} {s : Finset D} {i : D} :
    i ∈ middle rank s ↔ i ∈ s ∧ (∃ j ∈ s, rank j < rank i) ∧ (∃ k ∈ s, rank i < rank k) :=
  mem_filter

theorem middle_card (rank : D → ℕ) (inj : Function.Injective rank)
    (s : Finset D) (hs : 2 ≤ s.card) : (middle rank s).card + 2 = s.card := by
  classical
  have hn : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image rank hn
  obtain ⟨y, hy, hmax⟩ := s.exists_max_image rank hn
  have hxy : y ≠ x := by
    intro he
    subst y
    have hc : s ⊆ {x} := by
      intro i hi
      exact mem_singleton.mpr (inj (le_antisymm (hmax _ hi) (hmin _ hi)))
    have := card_le_card hc
    rw [card_singleton] at this
    omega
  have H : middle rank s = (s.erase x).erase y := by
    ext i
    simp only [mem_middle, mem_erase]
    constructor
    · rintro ⟨hi, ⟨a, ha, hl⟩, ⟨b, hb, hr⟩⟩
      exact ⟨fun h => (h ▸ hr : rank y < rank b).not_ge (hmax _ hb),
        fun h => (h ▸ hl : rank a < rank x).not_ge (hmin _ ha), hi⟩
    · rintro ⟨hiy, hix, hi⟩
      exact ⟨hi, ⟨x,hx,lt_of_le_of_ne (hmin i hi) (fun h => hix (inj h.symm))⟩,
        ⟨y,hy,lt_of_le_of_ne (hmax i hi) (fun h => hiy (inj h))⟩⟩
  rw [H]
  have := card_erase_add_one hx
  have := card_erase_add_one (mem_erase.mpr ⟨hxy, hy⟩)
  omega

/-- Count a finite incidence relation along either coordinate. -/
theorem incidence_sum {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (s : Finset X) (f : X → Finset Y) :
    ∑ x ∈ s, (f x).card = ∑ y : Y, (s.filter fun x => y ∈ f x).card := by
  simp_rw [card_filter]
  rw [sum_comm (s := (univ : Finset Y))]
  simp [sum_ite_mem]

def active [Fintype J] (k : J → ℕ) (d : ℕ) : Finset J :=
  univ.filter fun j => d ≤ k j

theorem multiplicity_sum [Fintype J] (M : ℕ) (k : J → ℕ) (hM : ∀ j, k j ≤ M) :
    ∑ d ∈ Icc 1 M, (active k d).card = ∑ j, k j := by
  classical
  rw [incidence_sum]
  apply sum_congr rfl
  intro j _
  have h : ((Icc 1 M).filter fun d => j ∈ active k d) = Icc 1 (k j) := by
    ext d
    simp only [mem_filter, mem_Icc, active, mem_univ, true_and]
    have := hM j
    omega
  rw [h, Nat.card_Icc]
  omega

/-- `P` indexes individual occurrences in the base words (including repetitions).
`flags i p` records the source ends traversed by realizations at occurrence `p`
at the end lying over `i`. The two signs of a letter use the same end `i`. -/
structure Diagram (D A V E J P : Type*) where
  direction : D ≃ A × Bool
  vertex : E × Bool → V
  label : E × Bool → D
  k : J → ℕ
  occ : A → Finset P
  owner : P → J
  other : D → P → D
  flags : D → P → Finset (E × Bool)

namespace Diagram
variable (X : Diagram D A V E J P)

def letter (i : D) : A := (X.direction i).1

def opp (i : D) : D := X.direction.symm (X.letter i, !(X.direction i).2)

def positions (a : A) (d : ℕ) : Finset P :=
  (X.occ a).filter fun p => d ≤ X.k (X.owner p)

/-- A turn from `i` to `j` at multiplicity at least `d`. -/
def Adj (d : ℕ) (i j : D) : Prop :=
  ∃ p ∈ X.positions (X.letter i) d, X.other i p = j

theorem adj_nested {d d' : ℕ} (h : d' ≤ d) {i j : D} (hij : X.Adj d i j) :
    X.Adj d' i j := by
  obtain ⟨p,hp,he⟩ := hij
  obtain ⟨ho,hk⟩ := mem_filter.mp hp
  exact ⟨p, mem_filter.mpr ⟨ho,h.trans hk⟩, he⟩

def LocallyInjective : Prop :=
  ∀ e f, X.vertex e = X.vertex f → X.label e = X.label f → e = f

/-- Consequences of reduced words, every vertex being used, and realizing the turns. -/
structure Turns : Prop where
  reduced : ∀ i, ∀ p ∈ X.occ (X.letter i), X.other i p ≠ i
  used : ∀ v, ∃ i, ∃ p ∈ X.occ (X.letter i), ∃ e ∈ X.flags i p, X.vertex e = v
  realized : ∀ i, ∀ p ∈ X.occ (X.letter i), ∀ e ∈ X.flags i p,
    X.label e = i ∧ ∃ f, X.vertex f = X.vertex e ∧ X.label f = X.other i p

section Source
variable [Fintype E] [DecidableEq V] [DecidableEq D]

def incident (v : V) : Finset D :=
  (univ.filter fun e => X.vertex e = v).image X.label

theorem incident_at (e : E × Bool) : X.label e ∈ X.incident (X.vertex e) :=
  mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem turn_incident (T : X.Turns) {i : D} {p : P} {e : E × Bool}
    (hp : p ∈ X.occ (X.letter i)) (he : e ∈ X.flags i p) :
    i ∈ X.incident (X.vertex e) ∧ X.other i p ∈ X.incident (X.vertex e) := by
  obtain ⟨hi, f, hv, hl⟩ := T.realized i p hp e he
  exact ⟨hi ▸ X.incident_at e, mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hv⟩,hl⟩⟩

theorem valence_two (T : X.Turns) (v : V) : 2 ≤ (X.incident v).card := by
  obtain ⟨i,p,hp,e,he,rfl⟩ := T.used v
  obtain ⟨hi,ho⟩ := X.turn_incident T hp he
  exact one_lt_card.mpr ⟨X.other i p, ho, i, hi, T.reduced _ _ hp⟩

variable [Fintype V]

theorem handshake (loc : X.LocallyInjective) :
    ∑ v, (X.incident v).card = 2 * Fintype.card E := by
  calc
    _ = ∑ v, (univ.filter fun e => X.vertex e = v).card := by
      apply sum_congr rfl
      intro v _
      apply card_image_of_injOn
      intro e he f hf hl
      exact loc e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hl
    _ = (univ : Finset (E × Bool)).card :=
      (card_eq_sum_card_fiberwise (f := X.vertex) (t := univ) (fun e _ => mem_univ _)).symm
    _ = _ := by rw [card_univ, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

def witnesses (rank : D → ℕ) (i : D) : Finset V :=
  univ.filter fun v => i ∈ middle rank (X.incident v)

theorem count_witnesses [Fintype D] (T : X.Turns) (loc : X.LocallyInjective)
    (rank : D → ℕ) (inj : Function.Injective rank) :
    (∑ i, (X.witnesses rank i).card) + 2 * Fintype.card V = 2 * Fintype.card E := by
  have h : ∑ v, ((middle rank (X.incident v)).card + 2) = 2 * Fintype.card E := by
    simp_rw [fun v => middle_card rank inj (X.incident v) (X.valence_two T v)]
    exact X.handshake loc
  rw [sum_add_distrib, incidence_sum] at h
  rw [sum_const_nat (m := 2) (f := fun _ : V => 2) (fun _ _ => rfl), card_univ,
    Nat.mul_comm (Fintype.card V)] at h
  exact h

end Source


section Components

/-- Abstract form of the conclusion of Lemma 3.3, with no numerical
bound postulated for subfamilies having more types than letters. -/
def NoBalanced : Prop :=
  ∀ (F : Finset J) (L : Finset A), F.Nonempty →
    (∀ j ∈ F, ∀ a, ∀ p ∈ X.occ a, X.owner p = j → a ∈ L) → F.card ≠ L.card

/-- Data from the cyclic parametrizations. Every position belongs to one
word, and its successor crosses the turn at the opposite end of the letter. -/
structure CyclicWords where
  start : P → D
  next : P → P
  occurs : ∀ a p, p ∈ X.occ a ↔ X.letter (start p) = a
  nonempty : ∀ j, ∃ p, X.owner p = j
  same : ∀ p, X.owner (next p) = X.owner p
  cyclic : ∀ p q, X.owner p = X.owner q → ∃ n : ℕ, next^[n] p = q
  turn : ∀ p, X.other (X.opp (start p)) p = start (next p)

/-- Only structural properties of the components are needed. Closure under
`opp` comes from the first graph move in Lemma 4.1. -/
structure Components (d : ℕ) (cs : Finset (Finset D)) : Prop where
  nonempty : ∀ C ∈ cs, C.Nonempty
  separate : (↑cs : Set (Finset D)).PairwiseDisjoint id
  cover : ∀ i j, X.Adj d i j → ∃ C ∈ cs, i ∈ C
  opposite : ∀ C ∈ cs, ∀ i ∈ C, X.opp i ∈ C
  closed : ∀ C ∈ cs, ∀ i ∈ C, ∀ j, X.Adj d i j → j ∈ C

@[simp] theorem letter_opp (i : D) : X.letter (X.opp i) = X.letter i := by
  simp [letter,opp]

variable [DecidableEq A]

theorem component_card {C : Finset D} (h : ∀ i ∈ C, X.opp i ∈ C) :
    C.card = 2 * (C.image X.letter).card := by
  have he : C.image X.direction = C.image X.letter ×ˢ (univ : Finset Bool) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,mem_univ _⟩
    · obtain ⟨a,b⟩ := z
      intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_product.mp hz).1
      by_cases hb : (X.direction i).2 = b
      · exact mem_image.mpr ⟨i,hi, Prod.ext rfl hb⟩
      · have hb' : (!(X.direction i).2) = b := by
          cases he : (X.direction i).2 <;> cases b <;> simp_all
        refine mem_image.mpr ⟨X.opp i, h _ hi, ?_⟩
        rw [opp, Equiv.apply_symm_apply, hb']
  have := congrArg Finset.card he
  rw [card_image_of_injective C X.direction.injective, card_product, card_univ,
    Fintype.card_bool, Nat.mul_comm] at this
  exact this

private theorem choose_part {U : Type*} (s : Finset U) (n : ℕ) (h : n ≤ s.card) :
    ∃ t : Finset U, t ⊆ s ∧ t.card = n := by
  classical
  induction n generalizing s with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨t,ht,hn⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hxt : x ∉ t := fun he => (mem_erase.mp (ht he)).1 rfl
    exact ⟨insert x t, insert_subset hx (ht.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hxt,hn]⟩

variable [Fintype J]

/-- Every occurrence of a type stays in the same component. -/
theorem word_supported (W : X.CyclicWords) {d : ℕ} {cs : Finset (Finset D)}
    (H : X.Components d cs) (j : J) (hj : j ∈ active X.k d) :
    ∃ C ∈ cs, ∀ a, ∀ p ∈ X.occ a, X.owner p = j → a ∈ C.image X.letter := by
  obtain ⟨b,hb⟩ := W.nonempty j
  have hk := (mem_filter.mp hj).2
  have adj : X.Adj d (W.start b) (X.other (W.start b) b) :=
    ⟨b,mem_filter.mpr ⟨(W.occurs _ _).mpr rfl, hb.symm ▸ hk⟩,rfl⟩
  obtain ⟨C,hC,hbC⟩ := H.cover _ _ adj
  refine ⟨C,hC,?_⟩
  intro a p hp hjp
  obtain ⟨n,hn⟩ := W.cyclic b p (hb.trans hjp.symm)
  have hr : ∀ m : ℕ, X.owner (W.next^[m] b) = j ∧ W.start (W.next^[m] b) ∈ C := by
    intro m
    induction m with
    | zero => exact ⟨hb,hbC⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(W.same _).trans ih.1, H.closed _ hC _ (H.opposite _ hC _ ih.2) _
        ⟨W.next^[m] b,mem_filter.mpr ⟨(W.occurs _ _).mpr (X.letter_opp _).symm,
          ih.1.symm ▸ hk⟩, W.turn _⟩⟩
  exact mem_image.mpr ⟨W.start p, hn ▸ (hr n).2, (W.occurs _ _).mp hp⟩

open scoped Classical in
noncomputable def supported (d : ℕ) (C : Finset D) : Finset J :=
  (active X.k d).filter fun j =>
    ∀ a, ∀ p ∈ X.occ a, X.owner p = j → a ∈ C.image X.letter

theorem component_gap (nb : X.NoBalanced) (d : ℕ) {C : Finset D} (hn : C.Nonempty) :
    (X.supported d C).card + 1 ≤ (C.image X.letter).card := by
  classical
  by_contra! h
  obtain ⟨F,hF,he⟩ := choose_part (X.supported d C) (C.image X.letter).card (by omega)
  have hf : F.Nonempty := card_pos.mp (he.symm ▸ card_pos.mpr (hn.image X.letter))
  exact nb F (C.image X.letter) hf (fun j hj => (mem_filter.mp (hF hj)).2) he

theorem cover_types (W : X.CyclicWords) {d : ℕ} {cs : Finset (Finset D)}
    (H : X.Components d cs) :
    (active X.k d).card ≤ ∑ C ∈ cs, (X.supported d C).card := by
  classical
  apply le_trans _ (card_biUnion_le (s := cs) (t := X.supported d))
  apply card_le_card
  intro j hj
  obtain ⟨C,hC,h⟩ := X.word_supported W H j hj
  exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hj,h⟩⟩

/-- Inequality (2), where the total number of letters is written as the sum
of the numbers of letters of the disjoint opposite-closed components. -/
theorem component_inequality (W : X.CyclicWords) (nb : X.NoBalanced)
    {d : ℕ} {cs : Finset (Finset D)} (H : X.Components d cs) :
    (active X.k d).card + cs.card ≤ ∑ C ∈ cs, (C.image X.letter).card := by
  calc
    _ ≤ (∑ C ∈ cs, (X.supported d C).card) + cs.card :=
      Nat.add_le_add_right (X.cover_types W H) _
    _ = ∑ C ∈ cs, ((X.supported d C).card + 1) := by
      rw [sum_add_distrib, sum_const_nat (f := fun _ : Finset D => 1) (m := 1)
        (fun _ _ => rfl), Nat.mul_one]
    _ ≤ _ := sum_le_sum fun C hC => X.component_gap nb d (H.nonempty _ hC)

variable [DecidableEq D]

theorem internal_level (W : X.CyclicWords) (nb : X.NoBalanced)
    (rank : D → ℕ) (inj : Function.Injective rank)
    {d : ℕ} {cs : Finset (Finset D)} (H : X.Components d cs) :
    2 * (active X.k d).card ≤ (cs.biUnion (middle rank)).card := by
  have pair : (↑cs : Set (Finset D)).PairwiseDisjoint (middle rank) := by
    intro C hC B hB hne
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (H.separate hC hB hne) (mem_middle.mp hi).1 (mem_middle.mp hj).1
  have hmid : (cs.biUnion (middle rank)).card + 2 * cs.card =
      2 * (∑ C ∈ cs, (C.image X.letter).card) := by
    rw [card_biUnion pair, Nat.mul_comm 2 cs.card,
      ← sum_const_nat (s := cs) (m := 2) (f := fun _ => 2) (fun _ _ => rfl),
      ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro C hC
    have hc := X.component_card (H.opposite C hC)
    have hp := card_pos.mpr ((H.nonempty C hC).image X.letter)
    exact (middle_card rank inj C (by omega)).trans hc
  have := X.component_inequality W nb H
  omega

end Components


section Splitting



def lengths [Fintype A] (d : ℕ) : ℕ := ∑ a, (X.positions a d).card

variable [DecidableEq P]
variable [Fintype E] [DecidableEq D] [DecidableEq E]

/-- Mixed ends above one fixed direction, hence counted once per mixed edge. -/
def mixed (i : D) (S : Finset P) : Finset (E × Bool) :=
  univ.filter fun e => X.label e = i ∧ (∃ p ∈ S, e ∈ X.flags i p) ∧
    ∃ p ∈ X.occ (X.letter i) \ S, e ∈ X.flags i p

/-- The minimality assumption uses the actual finite sets of positions and
mixed ends. A split is compared only if it does not raise the maximum. -/
def NoImprovingSplit (M : ℕ) : Prop :=
  ∀ i S, S ⊆ X.occ (X.letter i) → S.Nonempty → (X.occ (X.letter i) \ S).Nonempty →
    (X.mixed i S).card ≤ M →
    ∀ d ∈ Icc 1 M, (X.mixed i S).card < d →
      (X.positions (X.letter i) d ∩ S).Nonempty →
      (X.positions (X.letter i) d \ S).Nonempty → False

def early (rank : D → ℕ) (i : D) : Finset P :=
  (X.occ (X.letter i)).filter fun p => rank (X.other i p) < rank i

variable [DecidableEq V] [Fintype V]

theorem mixed_le_witnesses (T : X.Turns) (loc : X.LocallyInjective)
    (rank : D → ℕ) (inj : Function.Injective rank) (i : D) :
    (X.mixed i (X.early rank i)).card ≤ (X.witnesses rank i).card := by
  apply card_le_card_of_injOn X.vertex
  · intro e he
    obtain ⟨_,⟨p,hp,he₁⟩,⟨p',hp',he₂⟩⟩ := (mem_filter.mp he).2
    obtain ⟨hp₁,hlt⟩ := mem_filter.mp hp
    obtain ⟨hp₂,hn⟩ := mem_sdiff.mp hp'
    obtain ⟨hi,hj⟩ := X.turn_incident T hp₁ he₁
    have hk := (X.turn_incident T hp₂ he₂).2
    have hge : rank i ≤ rank (X.other i p') :=
      le_of_not_gt fun hs => hn (mem_filter.mpr ⟨hp₂,hs⟩)
    have hgt := lt_of_le_of_ne hge (fun h => T.reduced i p' hp₂ (inj h.symm))
    exact mem_filter.mpr ⟨mem_univ _,mem_middle.mpr ⟨hi,⟨_,hj,hlt⟩,⟨_,hk,hgt⟩⟩⟩
  · intro e he f hf hv
    exact loc e f hv ((mem_filter.mp he).2.1.trans (mem_filter.mp hf).2.1.symm)

/-- Lemma 4.2, including the zero-bigon case. -/
theorem splitting_a_letter (T : X.Turns) (loc : X.LocallyInjective)
    {M : ℕ} (minimal : X.NoImprovingSplit M)
    (rank : D → ℕ) (inj : Function.Injective rank) (i : D)
    {d : ℕ} (hd : d ∈ Icc 1 M)
    (before : ∃ j, X.Adj d i j ∧ rank j < rank i)
    (after : ∃ k, X.Adj d i k ∧ rank i < rank k) :
    d ≤ (X.witnesses rank i).card := by
  apply le_trans _ (X.mixed_le_witnesses T loc rank inj i)
  by_contra! hq
  obtain ⟨j,⟨p,hp,rfl⟩,hl⟩ := before
  obtain ⟨k,⟨r,hr,rfl⟩,ht⟩ := after
  have hpe : p ∈ X.early rank i := mem_filter.mpr ⟨(mem_filter.mp hp).1,hl⟩
  have hrn : r ∉ X.early rank i := fun h => ht.not_ge (mem_filter.mp h).2.le
  exact minimal i (X.early rank i) (filter_subset _ _) ⟨p,hpe⟩
    ⟨r,mem_sdiff.mpr ⟨(mem_filter.mp hr).1,hrn⟩⟩ (hq.le.trans (mem_Icc.mp hd).2)
    d hd hq ⟨p,mem_inter.mpr ⟨hp,hpe⟩⟩ ⟨r,mem_sdiff.mpr ⟨hr,hrn⟩⟩

end Splitting


section Total

variable [DecidableEq D]

def internalDirs (rank : D → ℕ) (cs : ℕ → Finset (Finset D)) (d : ℕ) : Finset D :=
  (cs d).biUnion (middle rank)

/-- Internality at a higher level implies internality at every lower
positive level. The order itself has to be unchanged. -/
theorem internal_downward (M : ℕ) (cs : ℕ → Finset (Finset D))
    (components : ∀ d ∈ Icc 1 M, X.Components d (cs d))
    (rank : D → ℕ) (bip : IsBipolar M rank cs X.Adj)
    {d d' : ℕ} (hd : d ∈ Icc 1 M) (hd' : d' ∈ Icc 1 M) (hle : d' ≤ d) :
    internalDirs rank cs d ⊆ internalDirs rank cs d' := by
  intro i hi
  obtain ⟨C,hC,hm⟩ := mem_biUnion.mp hi
  obtain ⟨hiC,hb⟩ := mem_middle.mp hm
  obtain ⟨⟨j,hj,hlt⟩,⟨k,hk,hgt⟩⟩ := bip d hd C hC i hiC hb
  have H := components d' hd'
  obtain ⟨B,hB,hiB⟩ := H.cover i j (X.adj_nested hle hj)
  have hc := H.closed B hB i hiB
  exact mem_biUnion.mpr ⟨B,hB,mem_middle.mpr ⟨hiB,⟨j,hc j (X.adj_nested hle hj),hlt⟩,
    ⟨k,hc k (X.adj_nested hle hk),hgt⟩⟩⟩

variable [Fintype D] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq P]
  [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- These hypotheses are the inputs *to* the finite counting argument.
They do not postulate either the estimate of Lemma 4.2 or inequality (2). -/
structure CountingData (M : ℕ) (cs : ℕ → Finset (Finset D)) : Prop where
  turns : X.Turns
  local_inj : X.LocallyInjective
  bounded : ∀ j, X.k j ≤ M
  unbalanced : X.NoBalanced
  components : ∀ d ∈ Icc 1 M, X.Components d (cs d)
  minimal : X.NoImprovingSplit M

variable {M : ℕ} {cs : ℕ → Finset (Finset D)}

omit [Fintype A] [DecidableEq A] [Fintype J] in
/-- Count (direction, level) pairs by direction. The subset argument also
works without using the initial segment property of `internal_downward`. -/
theorem sum_internal_le (H : X.CountingData M cs)
    (rank : D → ℕ) (inj : Function.Injective rank) (bip : IsBipolar M rank cs X.Adj) :
    (∑ d ∈ Icc 1 M, (internalDirs rank cs d).card) ≤
      ∑ i, (X.witnesses rank i).card := by
  rw [incidence_sum]
  apply sum_le_sum
  intro i _
  have sub : ((Icc 1 M).filter fun d => i ∈ internalDirs rank cs d) ⊆
      Icc 1 (X.witnesses rank i).card := by
    intro d hd
    obtain ⟨hdm,hi⟩ := mem_filter.mp hd
    obtain ⟨C,hC,hm⟩ := mem_biUnion.mp hi
    obtain ⟨hiC,hb⟩ := mem_middle.mp hm
    obtain ⟨hl,hr⟩ := bip d hdm C hC i hiC hb
    exact mem_Icc.mpr ⟨(mem_Icc.mp hdm).1,
      X.splitting_a_letter H.turns H.local_inj H.minimal rank inj i hdm hl hr⟩
  have := card_le_card sub
  rw [Nat.card_Icc] at this
  omega

omit [Fintype A] in
/-- The final counting inequality, in additive form to avoid any truncated subtraction.
The term `∑ j, X.k j` counts all realization disks, not just distinct types. -/
theorem inequality_three (W : X.CyclicWords) (H : X.CountingData M cs)
    (rank : D → ℕ) (inj : Function.Injective rank) (bip : IsBipolar M rank cs X.Adj) :
    2 * (∑ j, X.k j) + 2 * Fintype.card V ≤ 2 * Fintype.card E := by
  have h : 2 * (∑ j, X.k j) ≤ ∑ i, (X.witnesses rank i).card := by
    rw [← multiplicity_sum M X.k H.bounded, mul_sum]
    apply le_trans _ (X.sum_internal_le H rank inj bip)
    exact sum_le_sum fun d hd =>
      X.internal_level W H.unbalanced rank inj (H.components d hd)
  exact (Nat.add_le_add_right h _).trans_eq (X.count_witnesses H.turns H.local_inj rank inj)

omit [Fintype A] in
/-- A finite diagram with the preceding properties and a simultaneous
bipolar order cannot have positive Euler characteristic. -/
theorem no_counterexample (W : X.CyclicWords) (H : X.CountingData M cs)
    (order : ∃ rank, Function.Injective rank ∧ IsBipolar M rank cs X.Adj)
    (euler : Fintype.card E < Fintype.card V + (∑ j, X.k j)) : False := by
  obtain ⟨rank,inj,bip⟩ := order
  have := X.inequality_three W H rank inj bip
  omega

end Total
end Diagram
end CyclicTowers.Counting
