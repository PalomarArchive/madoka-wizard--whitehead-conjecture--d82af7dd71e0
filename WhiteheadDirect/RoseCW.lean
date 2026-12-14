import WhiteheadDirect.ConseqCorrection

/-!
# A finite CW structure from a marked disk attachment

Use the common point, the oriented bouquet edges and the attached disks
as the actual cells. Compactness of each individual parameter disk and
uniqueness of its interior fibres give the inverse-chart continuity.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose
universe u

namespace Charts

inductive Cell (J L : Type) : ℕ → Type u where
  | point : Cell J L 0
  | edge (l : L) : Cell J L 1
  | face (j : J) : Cell J L 2

variable {X : Type u} [TopologicalSpace X] {J L : Type} {n : ℕ}
  {a : Attachment X J 2} {r : J → FreeGroup L} (m : Marking a r)

theorem finite_cells [Finite J] [Finite L] (n : ℕ) : Finite (Cell.{u} J L n) := by
  match n with
  | 0 =>
    exact Finite.of_surjective (fun _ : Unit => Cell.point)
      (by intro c; cases c; exact ⟨(),rfl⟩)
  | 1 => exact Finite.of_surjective Cell.edge (by intro c; cases c; exact ⟨_,rfl⟩)
  | 2 => exact Finite.of_surjective Cell.face (by intro c; cases c; exact ⟨_,rfl⟩)
  | k+3 =>
    letI : IsEmpty (Cell.{u} J L (k+3)) := ⟨fun i => by cases i⟩
    infer_instance

theorem no_cells (n : ℕ) (hn : 2 < n) : IsEmpty (Cell.{u} J L n) := by
  constructor
  intro i
  cases i <;> omega

theorem eventually_empty : ∀ᶠ n in Filter.atTop, IsEmpty (Cell.{u} J L n) :=
  Filter.eventually_atTop.mpr ⟨3,fun n hn => no_cells n hn⟩

def time : C(Disk 1,I) :=
  ⟨fun z => TwoSphere.unpack z 0, (continuous_apply _).comp TwoSphere.unpack.continuous⟩

theorem time_injective : Function.Injective time := by
  intro z w h
  have he : TwoSphere.unpack z = TwoSphere.unpack w := by
    funext i
    rw [Fin.eq_zero i]
    exact h
  exact (TwoSphere.pack_unpack z).symm.trans
    ((congrArg TwoSphere.pack he).trans (TwoSphere.pack_unpack w))

theorem time_onto (s : I) : ∃ z, time z = s := by
  refine ⟨TwoSphere.pack (fun _ : Fin 1 => s),?_⟩
  exact congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0

theorem time_boundary (z : Disk 1) (hz : z.val ∈ sphere 0 1) :
    time z = 0 ∨ time z = 1 := by
  obtain ⟨i,hi⟩ := TwoSphere.unpack_rim hz
  rw [Fin.eq_zero i] at hi
  exact hi

theorem edge_away (l : L) (z : Disk 1) (hz : ‖z.val‖ < 1) :
    m.b.edge l (time z) ≠ m.pt := by
  intro h
  have hh := TwoSphere.pack_rim (x := TwoSphere.unpack z) ⟨0,m.b.away _ _ h⟩
  rw [TwoSphere.pack_unpack,mem_sphere,dist_zero_right] at hh
  exact hz.ne hh

def diskMap : (n : ℕ) → Cell.{u} J L n → C(Disk n,X)
  | _, .point => ContinuousMap.const _ m.pt.val
  | _, .edge l => (incl a.lower).comp ((m.b.edge l).toContinuousMap.comp time)
  | _, .face j => a.chart j

theorem same (c d : Cell.{u} J L n) (x y : Disk n) (hx : ‖x.val‖ < 1)
    (he : diskMap m n c x = diskMap m n d y) : c = d ∧ x = y := by
  cases c with
  | point =>
    cases d
    exact ⟨rfl,Subsingleton.elim _ _⟩
  | edge l =>
    cases d with
    | edge k =>
      have h : m.b.edge l (time x) = m.b.edge k (time y) := Subtype.ext he
      obtain ⟨rfl,ht⟩ := m.b.disjoint _ _ _ _ (edge_away m _ _ hx) h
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

theorem higher {k : ℕ} (c : Cell.{u} J L n) (d : Cell.{u} J L k)
    (x : Disk n) (y : Disk k) (hx : ‖x.val‖ < 1) (h : k < n) :
    diskMap m n c x ≠ diskMap m k d y := by
  cases c <;> cases d <;> try omega
  · intro e
    exact edge_away m _ _ hx (Subtype.ext e)
  · rename_i j
    intro e
    change a.chart j x = m.pt.val at e
    exact a.interior j x hx (e.symm ▸ m.pt.property)
  · rename_i j l
    intro e
    exact a.interior j x hx (e.symm ▸ (m.b.edge l (time y)).property)

open scoped Classical in
def total (c : Cell.{u} J L n) (z : Fin n → ℝ) : X :=
  if h : z ∈ closedBall 0 1 then diskMap m n c ⟨z,h⟩ else m.pt.val

theorem total_apply (c : Cell.{u} J L n) (z : Fin n → ℝ) (hz : z ∈ closedBall 0 1) :
    total m c z = diskMap m n c ⟨z,hz⟩ := by
  simp [total,hz]

theorem total_continuous (c : Cell.{u} J L n) :
    ContinuousOn (total m c) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have he : (closedBall 0 1).domRestrict (total m c) = (diskMap m n c : Disk n → X) := by
    funext z
    exact total_apply m c _ z.property
  rw [he]
  exact (diskMap m n c).continuous

theorem unique (c : Cell.{u} J L n) {x y : Fin n → ℝ}
    (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1) (he : total m c x = total m c y) :
    x = y := by
  rw [total_apply m c _ (ball_subset_closedBall hx),total_apply m c _ hy] at he
  have hn : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  exact congrArg Subtype.val
    (same m c c ⟨x,ball_subset_closedBall hx⟩ ⟨y,hy⟩ hn he).2

def chart (n : ℕ) (c : Cell.{u} J L n) : PartialEquiv (Fin n → ℝ) X :=
  Set.InjOn.toPartialEquiv (total m c) (ball 0 1)
    (fun _ hx _ hy he => unique m c hx (ball_subset_closedBall hy) he)

theorem inverse_continuous [T2Space X] (c : Cell.{u} J L n) :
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
    (univ : Set (Σ n, Cell.{u} J L n)).PairwiseDisjoint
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

theorem chart_disk (c : Cell.{u} J L n) (z : Disk n) :
    diskMap m n c z ∈ chart m n c '' closedBall 0 1 :=
  ⟨z.val,z.property,total_apply m c z.val z.property⟩

theorem base_mem :
    m.pt.val ∈ chart m 0 Cell.point '' closedBall 0 1 :=
  chart_disk m Cell.point (diskCenter 0)

theorem lower_mem (y : a.lower) :
    ∃ (n : ℕ) (_ : n < 2) (c : Cell.{u} J L n), y.val ∈ chart m n c '' closedBall 0 1 := by
  obtain ⟨t,rfl⟩ := m.b.quotient.surjective y
  rcases t with _|⟨l,s⟩
  · exact ⟨0,by decide,Cell.point,base_mem m⟩
  · obtain ⟨z,rfl⟩ := time_onto s
    exact ⟨1,by decide,Cell.edge l,chart_disk m (.edge l) z⟩

theorem frontier (n : ℕ) (c : Cell.{u} J L n) :
    MapsTo (chart m n c) (sphere 0 1)
      (⋃ k, ⋃ (_ : k < n), ⋃ d, chart m k d '' closedBall 0 1) := by
  intro x hx
  let z : Disk n := ⟨x,sphere_subset_closedBall hx⟩
  change total m c x ∈ _
  rw [total_apply m c _ z.property]
  cases c with
  | point =>
    rw [Subsingleton.elim x 0,mem_sphere,dist_self] at hx
    exact (zero_ne_one hx).elim
  | edge l =>
    refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨Cell.point,?_⟩⟩⟩
    change (m.b.edge l (time z)).val ∈ _
    rcases time_boundary z hx with h|h
    · rw [h,(m.b.edge l).source]
      exact base_mem m
    · rw [h,(m.b.edge l).target]
      exact base_mem m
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

variable [Finite J] [Finite L] [T2Space X]

@[instance_reducible] def cw : CWComplex (univ : Set X) :=
  CWComplex.mkFinite _ (Cell.{u} J L) (chart m) eventually_empty finite_cells
    (fun _ _ => rfl) (fun _ => total_continuous m) (fun _ => inverse_continuous m)
    (separate m) (frontier m) (cover m)

end Charts

variable {X : Type u} [TopologicalSpace X] {J L : Type}
    {a : Attachment X J 2} {r : J → FreeGroup L}

theorem Marking.joined (m : Marking a r) (x : X) : Joined m.pt.val x := by
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  rcases p with y|⟨j,z⟩
  · obtain ⟨t,rfl⟩ := m.b.quotient.surjective y
    rcases t with _|⟨l,s⟩
    · exact Joined.refl _
    · let f := (incl a.lower).comp (m.b.edge l).toContinuousMap
      let p : Path 0 s := ⟨⟨fun t => min t s,continuous_id.min continuous_const⟩,
        min_eq_left bot_le,min_eq_right le_top⟩
      have h : Joined (f 0) (f s) := ⟨p.map f.continuous⟩
      have hz : f 0 = m.pt.val := congrArg Subtype.val (m.b.edge l).source
      rw [hz] at h
      exact h
  · have h : Joined (a.chart j (square 0 0)) (a.chart j z) :=
      ⟨(PathConnectedSpace.somePath (square 0 0) z).map (a.chart j).continuous⟩
    rw [m.sides j 0 0 (.inl rfl)] at h
    exact h

/-- Every finite marked presentation carries a connected, finite CW
structure of dimension at most two on the given Hausdorff space. -/
theorem Marking.stage [T2Space X] [Finite J] [Finite L] (m : Marking a r) :
    ∃ c : CWComplex (Set.univ : Set X), letI := c
    CWComplex.Finite (Set.univ : Set X) ∧ DimLETwo (Set.univ : Set X) ∧ ConnectedSpace X := by
  letI : PathConnectedSpace X :=
    ⟨⟨m.pt.val⟩,fun x y => (m.joined x).symm.trans (m.joined y)⟩
  letI : CWComplex (Set.univ : Set X) := Charts.cw m
  refine ⟨Charts.cw m,?_,Charts.no_cells (J := J) (L := L),inferInstance⟩
  exact { eventually_isEmpty_cell := Charts.eventually_empty (J := J) (L := L)
          finite_cell := Charts.finite_cells (J := J) (L := L) }

end WhiteheadDirect.Rose
