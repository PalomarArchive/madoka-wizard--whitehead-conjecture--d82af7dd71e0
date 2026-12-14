import WhiteheadDirect.GraphSpaceData

/-!
# Cell structure on an attachment over a finite graph

Each vertex gives a zero-cell, including the isolated vertices. We use
the parametrized graph paths as the one-cell charts. Their open parts
are embedded and avoid all vertices, while the two-cell interiors
are disjoint from the entire lower graph.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover (Disk diskCenter)
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.GraphSpace.Charts
open Rose.Charts (time time_onto time_boundary time_injective)
universe u

inductive Cell (V E J : Type) : ℕ → Type u where
  | point (i : V) : Cell V E J 0
  | edge (e : E) : Cell V E J 1
  | face (j : J) : Cell V E J 2

variable {V E J : Type} {v : E × Bool → V} {n : ℕ}

def vertices : V ≃ Cell.{u} V E J 0 :=
  Equiv.ofBijective Cell.point
    ⟨fun _ _ h => Cell.point.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩

def edges : E ≃ Cell.{u} V E J 1 :=
  Equiv.ofBijective Cell.edge
    ⟨fun _ _ h => Cell.edge.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩

def faces : J ≃ Cell.{u} V E J 2 :=
  Equiv.ofBijective Cell.face
    ⟨fun _ _ h => Cell.face.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩

theorem no_cells (n : ℕ) (hn : 2 < n) : IsEmpty (Cell.{u} V E J n) := by
  constructor
  intro i
  cases i <;> omega

theorem eventually_empty : ∀ᶠ n in Filter.atTop, IsEmpty (Cell.{u} V E J n) :=
  Filter.eventually_atTop.mpr ⟨3,fun n hn => no_cells n hn⟩

theorem finite_cells [Finite V] [Finite E] [Finite J] (n : ℕ) : Finite (Cell.{u} V E J n) := by
  match n with
  | 0 => exact Finite.of_surjective vertices vertices.surjective
  | 1 => exact Finite.of_surjective edges edges.surjective
  | 2 => exact Finite.of_surjective faces faces.surjective
  | k+3 =>
    letI : IsEmpty (Cell.{u} V E J (k+3)) := no_cells _ (by omega)
    infer_instance

variable {X : Type u} [TopologicalSpace X]

structure Atlas (G : GraphSpace.{u} V E v) (a : Attachment X J 2) where
  base : G.space ≃ₜ a.lower

variable {G : GraphSpace.{u} V E v} {a : Attachment X J 2} (m : Atlas G a)

def diskMap : (n : ℕ) → Cell.{u} V E J n → C(Disk n,X)
  | _, .point i => ContinuousMap.const _ (m.base (G.point i)).val
  | _, .edge e => ⟨fun z => (m.base (G.path e (time z))).val,
      continuous_subtype_val.comp (m.base.continuous.comp
        ((G.path e).continuous.comp time.continuous))⟩
  | _, .face j => a.chart j

private theorem edge_away (z : Disk 1) (hz : ‖z.val‖ < 1) :
    ¬ (time z = 0 ∨ time z = 1) := by
  intro h
  have hh := TwoSphere.pack_rim (x := TwoSphere.unpack z) ⟨0,h⟩
  rw [TwoSphere.pack_unpack,mem_sphere,dist_zero_right] at hh
  exact hz.ne hh

theorem same (c d : Cell.{u} V E J n) (x y : Disk n) (hx : ‖x.val‖ < 1)
    (he : diskMap m n c x = diskMap m n d y) : c = d ∧ x = y := by
  cases c with
  | point i =>
    cases d with
    | point k =>
      have h : G.point i = G.point k := m.base.injective (Subtype.ext he)
      exact ⟨congrArg Cell.point (G.pinj h),Subsingleton.elim _ _⟩
  | edge e =>
    cases d with
    | edge f =>
      have h : G.path e (time x) = G.path f (time y) := m.base.injective (Subtype.ext he)
      have away := edge_away x hx
      obtain ⟨rfl,ht⟩ := G.disj e f _ _ (fun h => away (.inl h)) (fun h => away (.inr h)) h
      exact ⟨rfl,time_injective ht⟩
  | face j =>
    cases d with
    | face k =>
      change a.chart j x = a.chart k y at he
      have hy : ‖y.val‖ < 1 := by
        apply lt_of_le_of_ne (Attachment.disk_norm_le _)
        intro eq
        exact a.interior j x hx (he.symm ▸ a.boundary k y eq)
      obtain ⟨rfl,h⟩ := a.disjoint j k x y hx hy he
      exact ⟨rfl,h⟩

theorem higher {k : ℕ} (c : Cell.{u} V E J n) (d : Cell.{u} V E J k)
    (x : Disk n) (y : Disk k) (hx : ‖x.val‖ < 1) (h : k < n) :
    diskMap m n c x ≠ diskMap m k d y := by
  cases c <;> cases d <;> try omega
  · rename_i e i
    intro he
    exact edge_away x hx (G.away e (time x) i (m.base.injective (Subtype.ext he)))
  · rename_i j i
    intro he
    change a.chart j x = (m.base (G.point i)).val at he
    exact a.interior j x hx (he.symm ▸ Subtype.property _)
  · rename_i j e
    intro he
    change a.chart j x = (m.base (G.path e (time y))).val at he
    exact a.interior j x hx (he.symm ▸ Subtype.property _)

open scoped Classical in
def total (c : Cell.{u} V E J n) (z : Fin n → ℝ) : X :=
  if h : z ∈ closedBall 0 1 then diskMap m n c ⟨z,h⟩ else diskMap m n c (diskCenter n)

theorem total_apply (c : Cell.{u} V E J n) (z : Fin n → ℝ) (hz : z ∈ closedBall 0 1) :
    total m c z = diskMap m n c ⟨z,hz⟩ := by
  simp [total,hz]

theorem total_continuous (c : Cell.{u} V E J n) :
    ContinuousOn (total m c) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have he : (closedBall 0 1).domRestrict (total m c) = (diskMap m n c : Disk n → X) := by
    funext z
    exact total_apply m c _ z.property
  rw [he]
  exact (diskMap m n c).continuous

theorem unique (c : Cell.{u} V E J n) {x y : Fin n → ℝ}
    (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1) (he : total m c x = total m c y) :
    x = y := by
  rw [total_apply m c _ (ball_subset_closedBall hx),total_apply m c _ hy] at he
  have hn : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  exact congrArg Subtype.val
    (same m c c ⟨x,ball_subset_closedBall hx⟩ ⟨y,hy⟩ hn he).2

def chart (n : ℕ) (c : Cell.{u} V E J n) : PartialEquiv (Fin n → ℝ) X :=
  Set.InjOn.toPartialEquiv (total m c) (ball 0 1)
    (fun _ hx _ hy he => unique m c hx (ball_subset_closedBall hy) he)

theorem inverse_continuous [T2Space X] (c : Cell.{u} V E J n) :
    ContinuousOn (chart m n c).symm (chart m n c).target := by
  apply _root_.continuousOn_iff.mpr
  intro x hx t ht hxt
  let B : Set (Fin n → ℝ) := closedBall 0 1 \ t
  have hc : IsCompact B := (isCompact_closedBall _ _).diff ht
  have him := hc.image_of_continuousOn ((total_continuous m c).mono sdiff_subset)
  refine ⟨(total m c '' B)ᶜ,him.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨z,hz,he⟩
    have eq := unique m c ((chart m n c).map_target hx) hz.1
      (((chart m n c).right_inv hx).trans he.symm)
    exact hz.2 (eq ▸ hxt)
  · rintro y ⟨hy,hyt⟩
    by_contra hn
    exact hy ⟨(chart m n c).symm y,
      ⟨ball_subset_closedBall ((chart m n c).map_target hyt),hn⟩,
      (chart m n c).right_inv hyt⟩

theorem separate :
    (univ : Set (Σ n, Cell.{u} V E J n)).PairwiseDisjoint
      (fun z => chart m z.1 z.2 '' ball 0 1) := by
  rintro ⟨n,c⟩ _ ⟨k,d⟩ _ hn
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  change total m d y = total m c x at he
  let z : Disk n := ⟨x,ball_subset_closedBall hx⟩
  let w : Disk k := ⟨y,ball_subset_closedBall hy⟩
  rw [total_apply m d _ w.property,total_apply m c _ z.property] at he
  have hz : ‖z.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  have hw : ‖w.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hy
  rcases lt_trichotomy n k with h|h|h
  · exact higher m d c w z hw h he
  · subst k
    have eq := (same m d c w z hw he).1
    subst d
    exact hn rfl
  · exact higher m c d z w hz h he.symm

theorem chart_disk (c : Cell.{u} V E J n) (z : Disk n) :
    diskMap m n c z ∈ chart m n c '' closedBall 0 1 :=
  ⟨z.val,z.property,total_apply m c z.val z.property⟩

theorem base_mem (i : V) :
    (m.base (G.point i)).val ∈ chart m 0 (Cell.point i) '' closedBall 0 1 :=
  chart_disk m (Cell.point i) (diskCenter 0)

theorem lower_mem (y : a.lower) :
    ∃ (n : ℕ) (_ : n < 2) (c : Cell.{u} V E J n), y.val ∈ chart m n c '' closedBall 0 1 := by
  obtain ⟨x,rfl⟩ := m.base.surjective y
  rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
  · exact ⟨0,by decide,Cell.point i,base_mem m i⟩
  · obtain ⟨z,rfl⟩ := time_onto t
    exact ⟨1,by decide,Cell.edge e,chart_disk m (.edge e) z⟩

theorem frontier (n : ℕ) (c : Cell.{u} V E J n) :
    MapsTo (chart m n c) (sphere 0 1)
      (⋃ k, ⋃ (_ : k < n), ⋃ d, chart m k d '' closedBall 0 1) := by
  intro x hx
  let z : Disk n := ⟨x,sphere_subset_closedBall hx⟩
  change total m c x ∈ _
  rw [total_apply m c _ z.property]
  cases c with
  | point i =>
    rw [Subsingleton.elim x 0,mem_sphere,dist_self] at hx
    exact (zero_ne_one hx).elim
  | edge e =>
    refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ?_⟩⟩
    change ∃ i, (m.base (G.path e (time z))).val ∈ chart m 0 i '' closedBall 0 1
    rcases time_boundary z hx with h|h
    · rw [h,G.zero]
      exact ⟨_,base_mem m _⟩
    · rw [h,G.one]
      exact ⟨_,base_mem m _⟩
  | face j =>
    have hz : ‖z.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hx
    obtain ⟨k,hk,d,hd⟩ := lower_mem m ⟨a.chart j z,a.boundary j z hz⟩
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr ⟨d,hd⟩⟩⟩

theorem cover : (⋃ n, ⋃ c, chart m n c '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  rcases p with y|⟨j,z⟩
  · obtain ⟨k,_,d,hd⟩ := lower_mem m y
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨d,hd⟩⟩
  · exact mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨Cell.face j,chart_disk m (.face j) z⟩⟩

variable [Finite J] [Finite E] [Finite V] [T2Space X]

@[instance_reducible] def cw : CWComplex (univ : Set X) :=
  CWComplex.mkFinite _ (Cell.{u} V E J) (chart m) eventually_empty finite_cells
    (fun _ _ => rfl) (fun _ => total_continuous m) (fun _ => inverse_continuous m)
    (separate m) (frontier m) (cover m)

def stage : Stage.{u} where
  ambient := X
  carrier := univ
  cw := cw m
  dim := no_cells (V := V) (E := E) (J := J)

theorem finiteStage : CWComplex.Finite (stage m).carrier :=
  { eventually_isEmpty_cell := eventually_empty (V := V) (E := E) (J := J)
    finite_cell := finite_cells (V := V) (E := E) (J := J) }

def homeo : X ≃ₜ (stage m).carrier := (Homeomorph.Set.univ X).symm

attribute [local instance] Stage.internal

theorem map_stage (n : ℕ) (i : Cell.{u} V E J n) (z : Disk n) :
    RelCWComplex.map (C := (univ : Set (stage m).carrier)) n i z.val =
      homeo m (diskMap m n i z) := by
  apply Subtype.ext
  exact (RetainedCW.internal_value (stage m) n i z.val (mem_univ _)).trans
    (total_apply m i z.val z.property)

end WhiteheadDirect.GraphSpace.Charts
