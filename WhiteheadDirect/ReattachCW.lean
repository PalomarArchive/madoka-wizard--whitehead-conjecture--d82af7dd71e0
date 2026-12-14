import WhiteheadDirect.ReattachSpace

/-!
# Cell charts after changing the attaching maps

The old graph supplies all charts below dimension two. In dimension two
we use the quotient disks. A parameter in an open disk has no other
representative in its closed disk, which gives continuity of the inverse
on each open cell by compactness.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Reattachment.Realization
universe u

attribute [local instance] Stage.internal

variable {A : Stage.{u}}
  {r : RelCWComplex.cell A.carrier 2 → C(Period.S,EdgeMap.graph A.carrier)}
  (R : Realization r)

private def low {n : ℕ} (hn : n < 2) (i : RelCWComplex.cell A.carrier n) :
    C(Disk n,EdgeMap.graph A.carrier) :=
  ⟨fun z => ⟨characteristic (X := A.carrier) i z,characteristic_mem_lower (X := A.carrier) hn i z⟩,
    (characteristic (X := A.carrier) i).continuous.subtype_mk _⟩

def param : ∀ n, RelCWComplex.cell A.carrier n → C(Disk n,R.space)
  | 0, i => R.incl.comp (low (A := A) (by decide) i)
  | 1, i => R.incl.comp (low (A := A) (by decide) i)
  | 2, i => R.disk i
  | n+3, i => ((A.dim _ (by omega)).false i).elim

private theorem param_low {n : ℕ} (hn : n < 2) (i : RelCWComplex.cell A.carrier n)
    (z : Disk n) : R.param n i z = R.incl (low (A := A) hn i z) := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> rfl

private theorem norm_lt {n : ℕ} {z : Disk n} (hz : z.val ∈ ball 0 1) : ‖z.val‖ < 1 := by
  rwa [mem_ball,dist_zero_right] at hz

private theorem index {n k : ℕ} (i : RelCWComplex.cell A.carrier n)
    (j : RelCWComplex.cell A.carrier k) {z : Disk n} {w : Disk k}
    (hz : z.val ∈ ball 0 1) (hw : w.val ∈ ball 0 1)
    (he : R.param n i z = R.param k j w) :
    (⟨n,i⟩ : Σ n, RelCWComplex.cell A.carrier n) = ⟨k,j⟩ := by
  rcases lt_trichotomy n 2 with hn|rfl|hn
  · rw [R.param_low hn] at he
    rcases lt_trichotomy k 2 with hk|rfl|hk
    · rw [R.param_low hk] at he
      have hh := congrArg Subtype.val (R.injective he)
      exact RelCWComplex.eq_of_not_disjoint_openCell (C := (univ : Set A.carrier))
        (Set.not_disjoint_iff.mpr ⟨_,⟨z.val,hz,hh⟩,⟨w.val,hw,rfl⟩⟩)
    · exact (R.separate j w (norm_lt hw) _ he.symm).elim
    · exact ((A.dim k hk).false j).elim
  · rcases lt_trichotomy k 2 with hk|rfl|hk
    · rw [R.param_low hk] at he
      exact (R.separate i z (norm_lt hz) _ he).elim
    · rw [(R.unique i z (norm_lt hz) j w he).1]
    · exact ((A.dim k hk).false j).elim
  · exact ((A.dim n hn).false i).elim

private theorem param_unique (n : ℕ) (i : RelCWComplex.cell A.carrier n)
    {z w : Disk n} (hz : z.val ∈ ball 0 1)
    (he : R.param n i z = R.param n i w) : z = w := by
  rcases lt_trichotomy n 2 with hn|rfl|hn
  · rw [R.param_low hn,R.param_low hn] at he
    have hh : RelCWComplex.map (C := (univ : Set A.carrier)) n i z.val =
        RelCWComplex.map (C := (univ : Set A.carrier)) n i w.val :=
      congrArg Subtype.val (R.injective he)
    have hw : w.val ∈ ball 0 1 := by
      rw [mem_ball]
      apply lt_of_le_of_ne (mem_closedBall.mp w.property)
      intro hb
      exact (RelCWComplex.disjoint_skeletonLT_openCell (C := (univ : Set A.carrier))
        (j := i) le_rfl).notMem_of_mem_left
        (RelCWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set A.carrier)) n i ⟨w.val,hb,rfl⟩) ⟨z.val,hz,hh⟩
    exact Subtype.ext ((RelCWComplex.map (C := (univ : Set A.carrier)) n i).injOn
      (by rwa [RelCWComplex.source_eq]) (by rwa [RelCWComplex.source_eq]) hh)
  · exact (R.unique i z (norm_lt hz) i w he).2
  · exact ((A.dim n hn).false i).elim

open Classical in
private def total (n : ℕ) (i : RelCWComplex.cell A.carrier n) (z : Fin n → ℝ) : R.space :=
  if hz : z ∈ closedBall 0 1 then R.param n i ⟨z,hz⟩ else R.param n i (diskCenter n)

private theorem total_eq (n : ℕ) (i : RelCWComplex.cell A.carrier n) {z : Fin n → ℝ}
    (hz : z ∈ closedBall 0 1) : R.total n i z = R.param n i ⟨z,hz⟩ := by
  rw [total,dif_pos hz]

private theorem total_unique (n : ℕ) (i : RelCWComplex.cell A.carrier n)
    {x y : Fin n → ℝ} (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1)
    (he : R.total n i x = R.total n i y) : x = y := by
  rw [R.total_eq _ _ (ball_subset_closedBall hx),R.total_eq _ _ hy] at he
  have h := R.param_unique n i (z := ⟨x,ball_subset_closedBall hx⟩) (w := ⟨y,hy⟩) hx he
  exact congrArg (fun z : Disk n => z.val) h

def cellMap (n : ℕ) (i : RelCWComplex.cell A.carrier n) :
    PartialEquiv (Fin n → ℝ) R.space :=
  Set.InjOn.toPartialEquiv (R.total n i) (ball 0 1)
    (fun _ hx _ hy he => R.total_unique n i hx (ball_subset_closedBall hy) he)

theorem cellMap_eq (n : ℕ) (i : RelCWComplex.cell A.carrier n) (z : Disk n) :
    R.cellMap n i z.val = R.param n i z := R.total_eq n i z.property

private theorem cellMap_continuous (n : ℕ) (i : RelCWComplex.cell A.carrier n) :
    ContinuousOn (R.cellMap n i) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  rw [show (closedBall 0 1).domRestrict (R.cellMap n i) = R.param n i from
    funext (R.cellMap_eq n i)]
  exact (R.param n i).continuous

private theorem inverse_continuous (n : ℕ) (i : RelCWComplex.cell A.carrier n) :
    ContinuousOn (R.cellMap n i).symm (R.cellMap n i).target := by
  apply _root_.continuousOn_iff.mpr
  intro x hx t ht hxt
  let B : Set (Fin n → ℝ) := closedBall 0 1 \ t
  have hc : IsCompact B := (isCompact_closedBall _ _).diff ht
  have him := hc.image_of_continuousOn ((R.cellMap_continuous n i).mono sdiff_subset)
  refine ⟨(R.cellMap n i '' B)ᶜ,him.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨z,hz,he⟩
    have eq := R.total_unique n i ((R.cellMap n i).map_target hx) hz.1
      (((R.cellMap n i).right_inv hx).trans he.symm)
    exact hz.2 (eq ▸ hxt)
  · rintro y ⟨hy,hyt⟩
    by_contra hn
    exact hy ⟨(R.cellMap n i).symm y,
      ⟨ball_subset_closedBall ((R.cellMap n i).map_target hyt),hn⟩,
      (R.cellMap n i).right_inv hyt⟩

private theorem pairwise :
    (univ : Set (Σ n, RelCWComplex.cell A.carrier n)).PairwiseDisjoint
      (fun z => R.cellMap z.1 z.2 '' ball 0 1) := by
  rintro ⟨n,i⟩ _ ⟨k,j⟩ _ hn
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  apply hn
  let z : Disk n := ⟨x,ball_subset_closedBall hx⟩
  let w : Disk k := ⟨y,ball_subset_closedBall hy⟩
  apply R.index i j (z := z) (w := w) hx hy
  exact (R.cellMap_eq n i z).symm.trans (he.symm.trans (R.cellMap_eq k j w))

private theorem graph_cover (g : EdgeMap.graph A.carrier) :
    ∃ k, k < 2 ∧ ∃ j, ∃ w : Disk k, R.param k j w = R.incl g := by
  rcases EdgeMap.cover g with ⟨v,rfl⟩|⟨e,t,rfl⟩
  · exact ⟨0,by decide,v,diskCenter 0,rfl⟩
  · exact ⟨1,by decide,e,TwoSphere.pack (fun _ : Fin 1 => t),rfl⟩

private theorem rim {n : ℕ} (i : RelCWComplex.cell A.carrier n) {z : Fin n → ℝ}
    (hz : z ∈ sphere 0 1) :
    ∃ k, k < n ∧ ∃ j, ∃ w : Disk k,
      R.param k j w = R.param n i ⟨z,sphere_subset_closedBall hz⟩ := by
  rcases lt_trichotomy n 2 with hn|rfl|hn
  · obtain ⟨J,hJ⟩ := CWComplex.mapsTo' (C := (univ : Set A.carrier)) n i
    have hh := hJ hz
    simp only [Set.mem_iUnion] at hh
    obtain ⟨k,hk,j,_,w,hw,he⟩ := hh
    refine ⟨k,hk,j,⟨w,hw⟩,?_⟩
    rw [R.param_low (hk.trans hn),R.param_low hn]
    exact congrArg R.incl (Subtype.ext he)
  · obtain ⟨k,hk,j,w,he⟩ := R.graph_cover (r i ⟨z,hz⟩)
    exact ⟨k,hk,j,w,he.trans (R.boundary i ⟨z,hz⟩).symm⟩
  · exact ((A.dim n hn).false i).elim

private theorem frontier (n : ℕ) (i : RelCWComplex.cell A.carrier n) :
    MapsTo (R.cellMap n i) (sphere 0 1)
      (⋃ k, ⋃ (_ : k < n), ⋃ j, R.cellMap k j '' closedBall 0 1) := by
  intro z hz
  obtain ⟨k,hk,j,w,he⟩ := R.rim i hz
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr
    ⟨j,w.val,w.property,(R.cellMap_eq k j w).trans
      (he.trans (R.cellMap_eq n i _).symm)⟩⟩⟩

private theorem covers : (⋃ n, ⋃ i, R.cellMap n i '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro x
  rcases R.cover x with ⟨g,rfl⟩|⟨i,z,rfl⟩
  · obtain ⟨k,_,j,w,he⟩ := R.graph_cover g
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr
      ⟨j,w.val,w.property,(R.cellMap_eq k j w).trans he⟩⟩
  · exact mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨i,z.val,z.property,R.cellMap_eq 2 i z⟩⟩

variable (hf : CWComplex.Finite A.carrier)

@[instance_reducible] def cw (hf : CWComplex.Finite A.carrier) :
    CWComplex (univ : Set R.space) :=
  CWComplex.mkFinite _ (RelCWComplex.cell A.carrier) R.cellMap hf.eventually_isEmpty_cell
    hf.finite_cell (fun _ _ => rfl) R.cellMap_continuous R.inverse_continuous R.pairwise
    R.frontier R.covers

def stage (hf : CWComplex.Finite A.carrier) : Stage.{u} where
  ambient := R.space
  carrier := univ
  cw := R.cw hf
  dim := A.dim

theorem finiteStage : CWComplex.Finite (R.stage hf).carrier :=
  { eventually_isEmpty_cell := hf.eventually_isEmpty_cell, finite_cell := hf.finite_cell }

def homeo (hf : CWComplex.Finite A.carrier) : R.space ≃ₜ (R.stage hf).carrier :=
  (Homeomorph.Set.univ _).symm

theorem map_stage (n : ℕ) (i : RelCWComplex.cell A.carrier n) (z : Disk n) :
    RelCWComplex.map (C := (univ : Set (R.stage hf).carrier)) n i z.val =
      R.homeo hf (R.param n i z) := by
  apply Subtype.ext
  exact (RetainedCW.internal_value (R.stage hf) n i z.val (mem_univ _)).trans (R.cellMap_eq n i z)

end WhiteheadDirect.Reattachment.Realization
