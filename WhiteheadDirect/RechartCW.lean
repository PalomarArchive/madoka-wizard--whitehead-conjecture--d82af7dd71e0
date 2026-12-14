import WhiteheadDirect.RetainedCW

/-!
# Replacing the characteristic maps of the two-cells

The open cells and the images of their frontiers are kept fixed. A
continuous replacement on a closed disk need only have singleton fibres
through its interior points. Compactness of the disk then gives continuity
of the inverse on the open image.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
noncomputable section
namespace WhiteheadDirect

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

structure RechartCW (d : OldCell X 2 → C(Disk 2,X)) : Prop where
  inj : ∀ j (z w : Disk 2), ‖z.val‖ < 1 → d j z = d j w → z = w
  interior : ∀ j, d j '' {z : Disk 2 | ‖z.val‖ < 1} = RelCWComplex.openCell 2 j
  frontier : ∀ j, d j '' {z : Disk 2 | ‖z.val‖ = 1} = RelCWComplex.cellFrontier 2 j

namespace RechartCW

variable {d : OldCell X 2 → C(Disk 2,X)} (h : RechartCW d)

open scoped Classical in
private def total (d : OldCell X 2 → C(Disk 2,X)) (j : OldCell X 2) (z : Fin 2 → ℝ) : X :=
  if hz : z ∈ closedBall 0 1 then d j ⟨z,hz⟩ else RelCWComplex.map 2 j z

private theorem total_apply (j : OldCell X 2) (z : Fin 2 → ℝ) (hz : z ∈ closedBall 0 1) :
    total d j z = d j ⟨z,hz⟩ := by
  simp [total,hz]

private theorem total_continuous (j : OldCell X 2) :
    ContinuousOn (total d j) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have eq : (closedBall 0 1).domRestrict (total d j) = (d j : Disk 2 → X) :=
    funext fun z => total_apply j _ z.property
  rw [eq]
  exact (d j).continuous

include h in
private theorem unique (j : OldCell X 2) {z w : Fin 2 → ℝ}
    (hz : z ∈ ball 0 1) (hw : w ∈ closedBall 0 1)
    (he : total d j z = total d j w) : z = w := by
  rw [total_apply j z (ball_subset_closedBall hz),total_apply j w hw] at he
  have lt : ‖z‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hz
  exact congrArg Subtype.val (h.inj j ⟨z,ball_subset_closedBall hz⟩ ⟨w,hw⟩ lt he)

def chart : ∀ n : ℕ, OldCell X n → PartialEquiv (Fin n → ℝ) X
  | 0, i => RelCWComplex.map 0 i
  | 1, i => RelCWComplex.map 1 i
  | 2, i => Set.InjOn.toPartialEquiv (total d i) (ball 0 1)
      (fun _ hx _ hy he => h.unique i hx (ball_subset_closedBall hy) he)
  | n+3, i => RelCWComplex.map (n+3) i

theorem chart_other (n : ℕ) (i : OldCell X n) (hn : n ≠ 2) :
    h.chart n i = RelCWComplex.map n i := by
  match n with
  | 0 | 1 | _+3 => rfl
  | 2 => exact (hn rfl).elim

theorem source (n : ℕ) (i : OldCell X n) : (h.chart n i).source = ball 0 1 := by
  by_cases hn : n = 2
  · subst n
    rfl
  · rw [h.chart_other n i hn,RelCWComplex.source_eq]

theorem continuous_chart (n : ℕ) (i : OldCell X n) :
    ContinuousOn (h.chart n i) (closedBall 0 1) := by
  by_cases hn : n = 2
  · subst n
    exact total_continuous i
  · rw [h.chart_other n i hn]
    exact RelCWComplex.continuousOn n i

theorem inverse_continuous [T2Space X] (n : ℕ) (i : OldCell X n) :
    ContinuousOn (h.chart n i).symm (h.chart n i).target := by
  by_cases hn : n = 2
  · subst n
    apply _root_.continuousOn_iff.mpr
    intro x hx t ht hxt
    let B : Set (Fin 2 → ℝ) := closedBall 0 1 \ t
    have hc : IsCompact B := (isCompact_closedBall _ _).diff ht
    have him := hc.image_of_continuousOn ((h.continuous_chart 2 i).mono sdiff_subset)
    refine ⟨(h.chart 2 i '' B)ᶜ,him.isClosed.isOpen_compl,?_,?_⟩
    · rintro ⟨z,hz,he⟩
      have eq := h.unique i ((h.chart 2 i).map_target hx) hz.1
        (((h.chart 2 i).right_inv hx).trans he.symm)
      exact hz.2 (eq ▸ hxt)
    · rintro y ⟨hy,hyt⟩
      by_contra hn
      exact hy ⟨(h.chart 2 i).symm y,
        ⟨ball_subset_closedBall ((h.chart 2 i).map_target hyt),hn⟩,
        (h.chart 2 i).right_inv hyt⟩
  · rw [h.chart_other n i hn]
    exact RelCWComplex.continuousOn_symm n i

private theorem image_two (i : OldCell X 2) {S : Set (Fin 2 → ℝ)}
    (hs : S ⊆ closedBall 0 1) :
    h.chart 2 i '' S = d i '' {z : Disk 2 | z.val ∈ S} := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,hs hz⟩,hz,(total_apply i z (hs hz)).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.val,hz,total_apply i _ z.property⟩

theorem chart_open (n : ℕ) (i : OldCell X n) :
    h.chart n i '' ball 0 1 = RelCWComplex.openCell n i := by
  by_cases hn : n = 2
  · subst n
    rw [h.image_two i ball_subset_closedBall,← h.interior i]
    simp only [mem_ball,dist_zero_right]
  · rw [h.chart_other n i hn]
    rfl

theorem chart_frontier (n : ℕ) (i : OldCell X n) :
    h.chart n i '' sphere 0 1 = RelCWComplex.cellFrontier n i := by
  by_cases hn : n = 2
  · subst n
    rw [h.image_two i sphere_subset_closedBall,← h.frontier i]
    simp only [mem_sphere,dist_zero_right]
  · rw [h.chart_other n i hn]
    rfl

theorem chart_closed (n : ℕ) (i : OldCell X n) :
    h.chart n i '' closedBall 0 1 = RelCWComplex.closedCell n i := by
  have eq : closedBall (0 : Fin n → ℝ) 1 = sphere 0 1 ∪ ball 0 1 := by
    ext z
    rw [mem_closedBall,mem_union,mem_sphere,mem_ball]
    exact le_iff_eq_or_lt
  rw [eq,image_union,h.chart_frontier,h.chart_open,
    RelCWComplex.cellFrontier_union_openCell_eq_closedCell]

theorem separate : (univ : Set (Σ n, OldCell X n)).PairwiseDisjoint
    (fun z => h.chart z.1 z.2 '' ball 0 1) := by
  rintro ⟨n,i⟩ _ ⟨k,j⟩ _ hn
  change Disjoint (h.chart n i '' ball 0 1) (h.chart k j '' ball 0 1)
  rw [h.chart_open,h.chart_open]
  exact RelCWComplex.disjoint_openCell_of_ne hn

theorem lower (n : ℕ) (i : OldCell X n) : MapsTo (h.chart n i) (sphere 0 1)
    (⋃ k, ⋃ (_ : k < n), ⋃ j, h.chart k j '' closedBall 0 1) := by
  intro z hz
  have hf : h.chart n i z ∈ RelCWComplex.cellFrontier n i :=
    h.chart_frontier n i ▸ mem_image_of_mem _ hz
  obtain ⟨_,hh⟩ := CWComplex.cellFrontier_subset_finite_closedCell n i
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hh hf)
  obtain ⟨lt,hk⟩ := mem_iUnion.mp hk
  obtain ⟨j,hj⟩ := mem_iUnion.mp hk
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨lt,mem_iUnion.mpr
    ⟨j,(h.chart_closed k j).symm ▸ (mem_iUnion.mp hj).choose_spec⟩⟩⟩

theorem cover : (⋃ n, ⋃ i, h.chart n i '' closedBall 0 1) = univ := by
  simp only [h.chart_closed]
  exact CWComplex.union

variable [T2Space X] [fin : CWComplex.Finite (univ : Set X)]

/-- New finite CW structure with the original cell types in every dimension. -/
@[instance_reducible] def cw : CWComplex (univ : Set X) :=
  CWComplex.mkFinite _ (OldCell X) h.chart fin.eventually_isEmpty_cell fin.finite_cell
    h.source h.continuous_chart h.inverse_continuous h.separate h.lower h.cover

theorem finiteCW : letI := h.cw; CWComplex.Finite (univ : Set X) := by
  letI := h.cw
  exact { eventually_isEmpty_cell := fin.eventually_isEmpty_cell, finite_cell := fin.finite_cell }

theorem dimCW (hd : DimLETwo (univ : Set X)) :
    letI := h.cw
    DimLETwo (univ : Set X) := hd

theorem map_two (i : OldCell X 2) (z : Disk 2) :
    letI := h.cw
    @RelCWComplex.map X _ (univ : Set X) ∅ inferInstance 2 i z.val = d i z :=
  total_apply i _ z.property

theorem map_other (n : ℕ) (i : OldCell X n) (hn : n ≠ 2) :
    let old := RelCWComplex.map n i
    letI := h.cw
    @RelCWComplex.map X _ (univ : Set X) ∅ inferInstance n i = old :=
  h.chart_other n i hn

theorem openCell_eq (n : ℕ) (i : OldCell X n) :
    let old := RelCWComplex.openCell n i
    letI := h.cw
    @RelCWComplex.openCell X _ (univ : Set X) ∅ inferInstance n i = old :=
  h.chart_open n i

theorem cellFrontier_eq (n : ℕ) (i : OldCell X n) :
    let old := RelCWComplex.cellFrontier n i
    letI := h.cw
    @RelCWComplex.cellFrontier X _ (univ : Set X) ∅ inferInstance n i = old :=
  h.chart_frontier n i

theorem closedCell_eq (n : ℕ) (i : OldCell X n) :
    let old := RelCWComplex.closedCell n i
    letI := h.cw
    @RelCWComplex.closedCell X _ (univ : Set X) ∅ inferInstance n i = old :=
  h.chart_closed n i

end RechartCW
end WhiteheadDirect
