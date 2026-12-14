/-
Adapted from OpenAI's openai-math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/GroupTheory/FiniteType/RelativeChains.lean.
Apache License 2.0. See LICENSE-OpenAI.
Changes: adapted CWExtension to relative CW structures, narrowed imports, changed namespace,
replaced the quotient proof by compactness for finite stages.
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.CWComplex.Classical.Subcomplex

open Set Topology Metric


namespace CyclicTowers.CWStage
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {C D : Set X} [RelCWComplex C D]

abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
abbrev Boundary (n : ℕ) := sphere (0 : Fin n → ℝ) 1

abbrev Skel (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) :=
  (RelCWComplex.skeletonLT C (n : ℕ∞) : Set X)

def skelIncl (n : ℕ) : C(Skel C n,Skel C (n+1)) :=
  ⟨fun x => ⟨x,RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

def charSkel (n : ℕ) (i : RelCWComplex.cell C n) : C(Disk n,Skel C (n+1)) :=
  ⟨fun v => ⟨RelCWComplex.map n i v,
      RelCWComplex.closedCell_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
    (continuousOn_iff_continuous_restrict.mp (RelCWComplex.continuousOn n i)).subtype_mk _⟩

def boundarySkel (n : ℕ) (i : RelCWComplex.cell C n) : C(Boundary n,Skel C n) :=
  ⟨fun v => ⟨RelCWComplex.map n i v,
      RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
    (continuousOn_iff_continuous_restrict.mp
      ((RelCWComplex.continuousOn n i).mono sphere_subset_closedBall)).subtype_mk _⟩

def stageQuot (n : ℕ) : C(Skel C n ⊕ (Σ _i : RelCWComplex.cell C n, Disk n),Skel C (n+1)) :=
  ⟨Sum.elim (skelIncl n) (fun z => charSkel n z.1 z.2),
    continuous_sum_dom.mpr ⟨(skelIncl n).continuous,continuous_sigma (fun i => (charSkel n i).continuous)⟩⟩

theorem stageQuot_surjective (n : ℕ) : Function.Surjective (stageQuot (C := C) n) := by
  intro x
  have hx := x.2
  change (x : X) ∈ (RelCWComplex.skeletonLT C ((n:ℕ∞)+1) : Set X) at hx
  rw [← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
  rcases hx with hx | hx
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · rcases mem_iUnion.mp hx with ⟨i,v,hv,hvx⟩
    exact ⟨Sum.inr ⟨i,⟨v,hv⟩⟩,Subtype.ext hvx⟩


variable [CompactSpace X] [RelCWComplex.FiniteType C]

theorem stageQuot_isQuotientMap (n : ℕ) : IsQuotientMap (stageQuot (C := C) n) := by
  letI : CompactSpace (Skel C n) :=
    isCompact_iff_compactSpace.mp (RelCWComplex.skeletonLT C n).closed.isCompact
  letI : Finite (RelCWComplex.cell C n) := RelCWComplex.FiniteType.finite_cell n
  exact IsQuotientMap.of_surjective_continuous (stageQuot_surjective n) (stageQuot n).continuous

omit [CompactSpace X] [RelCWComplex.FiniteType C] in theorem boundary_of_mem_skel (n : ℕ) (i : RelCWComplex.cell C n) (v : Disk n)
    (hv : RelCWComplex.map n i v ∈ Skel C n) : (v : Fin n → ℝ) ∈ sphere 0 1 := by
  have hn : (v : Fin n → ℝ) ∉ ball 0 1 := by
    intro hb
    exact (RelCWComplex.disjoint_skeletonLT_openCell (C := C) (j := i) le_rfl).notMem_of_mem_left hv
      ⟨v,hb,rfl⟩
  rw [mem_sphere]
  exact le_antisymm v.2 (le_of_not_gt hn)

def stageData (n : ℕ) (f : C(Skel C n,Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y)) :
    C(Skel C n ⊕ (Σ _i : RelCWComplex.cell C n,Disk n),Y) :=
  ⟨Sum.elim f (fun z => g z.1 z.2),continuous_sum_dom.mpr
    ⟨f.continuous,continuous_sigma (fun i => (g i).continuous)⟩⟩

omit [CompactSpace X] [RelCWComplex.FiniteType C] in theorem stageData_factors (n : ℕ) (f : C(Skel C n,Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y))
    (hg : ∀ i (v : Boundary n),g i ⟨v,sphere_subset_closedBall v.2⟩ = f (boundarySkel n i v)) :
    Function.FactorsThrough (stageData n f g) (stageQuot n) := by
  intro a b hab
  have eqval := congrArg Subtype.val hab
  simp only [stageQuot,skelIncl,charSkel,ContinuousMap.coe_mk] at eqval
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg f (Subtype.ext eqval)
    | inr b =>
      change (a : X) = RelCWComplex.map n b.1 b.2 at eqval
      have hv : (b.2 : Fin n → ℝ) ∈ sphere 0 1 :=
        boundary_of_mem_skel n b.1 b.2 (eqval ▸ a.2)
      exact (congrArg f (Subtype.ext eqval)).trans (hg b.1 ⟨b.2,hv⟩).symm
  | inr a =>
    cases b with
    | inl b =>
      change RelCWComplex.map n a.1 a.2 = (b : X) at eqval
      have hv : (a.2 : Fin n → ℝ) ∈ sphere 0 1 :=
        boundary_of_mem_skel n a.1 a.2 (eqval.symm ▸ b.2)
      exact (hg a.1 ⟨a.2,hv⟩).trans (congrArg f (Subtype.ext eqval))
    | inr b =>
      change RelCWComplex.map n a.1 a.2 = RelCWComplex.map n b.1 b.2 at eqval
      by_cases ha : (a.2 : Fin n → ℝ) ∈ sphere 0 1
      · have hb : (b.2 : Fin n → ℝ) ∈ sphere 0 1 :=
          boundary_of_mem_skel n b.1 b.2 (eqval ▸
            RelCWComplex.cellFrontier_subset_skeletonLT n a.1 ⟨a.2,ha,rfl⟩)
        exact (hg a.1 ⟨a.2,ha⟩).trans
          ((congrArg f (Subtype.ext eqval)).trans (hg b.1 ⟨b.2,hb⟩).symm)
      · have ha' : (a.2 : Fin n → ℝ) ∈ ball 0 1 := lt_of_le_of_ne a.2.2 ha
        have hb : (b.2 : Fin n → ℝ) ∉ sphere 0 1 := by
          intro hb
          exact ha (boundary_of_mem_skel n a.1 a.2 (eqval.symm ▸
            RelCWComplex.cellFrontier_subset_skeletonLT n b.1 ⟨b.2,hb,rfl⟩))
        have hb' : (b.2 : Fin n → ℝ) ∈ ball 0 1 := lt_of_le_of_ne b.2.2 hb
        have hi : a.1 = b.1 := by
          by_contra hi
          exact (RelCWComplex.disjoint_openCell_of_ne (C := C) (by simp [hi] :
            (⟨n,a.1⟩ : Σ n,RelCWComplex.cell C n) ≠ ⟨n,b.1⟩)).notMem_of_mem_left
              ⟨a.2,ha',rfl⟩ ⟨b.2,hb',eqval.symm⟩
        rcases a with ⟨i,v⟩
        rcases b with ⟨j,w⟩
        dsimp at hi
        subst j
        have he : v = w := Subtype.ext ((RelCWComplex.map n i).injOn
          (by simpa [RelCWComplex.source_eq] using ha')
          (by simpa [RelCWComplex.source_eq] using hb') eqval)
        exact congrArg (g i) he

def extendSkel (n : ℕ) (f : C(Skel C n,Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y))
    (hg : ∀ i (v : Boundary n),g i ⟨v,sphere_subset_closedBall v.2⟩ = f (boundarySkel n i v)) :
    C(Skel C (n+1),Y) :=
  (stageQuot_isQuotientMap n).lift (stageData n f g) (stageData_factors n f g hg)

@[simp] theorem extendSkel_prior (n : ℕ) (f : C(Skel C n,Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y))
    (hg : ∀ i (v : Boundary n),g i ⟨v,sphere_subset_closedBall v.2⟩ = f (boundarySkel n i v))
    (x : Skel C n) : extendSkel n f g hg (skelIncl n x) = f x :=
  DFunLike.congr_fun ((stageQuot_isQuotientMap n).lift_comp (stageData n f g) (stageData_factors n f g hg)) (Sum.inl x)

@[simp] theorem extendSkel_disk (n : ℕ) (f : C(Skel C n,Y))
    (g : ∀ _ : RelCWComplex.cell C n, C(Disk n,Y))
    (hg : ∀ i (v : Boundary n),g i ⟨v,sphere_subset_closedBall v.2⟩ = f (boundarySkel n i v))
    (i : RelCWComplex.cell C n) (v : Disk n) : extendSkel n f g hg (charSkel n i v) = g i v :=
  DFunLike.congr_fun ((stageQuot_isQuotientMap n).lift_comp (stageData n f g) (stageData_factors n f g hg)) (Sum.inr (⟨i,v⟩ : Σ _j : RelCWComplex.cell C n,Disk n))

end
end CyclicTowers.CWStage
