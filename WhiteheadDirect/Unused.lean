import WhiteheadDirect.Bridge
import WhiteheadDirect.PeriodLift

/-!
# An unused edge must separate its endpoints

Wind once on the distinguished edge and take the zero value on the rest
of the complex. Any real lift separates the two endpoints by one. It is
constant on each closed cell of the complement, so the two sides can be
chosen as actual subcomplexes, including when a side is just a vertex.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

variable {X : Type*} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

/-- The two endpoints may initially coincide. No separation or
injectivity at the endpoints is assumed. -/
structure FreeArc (C : CWComplex.Subcomplex (Set.univ : Set X)) (e : C(I,X)) : Prop where
  attach : ∀ t, e t ∈ (C : Set X) ↔ t = 0 ∨ t = 1
  cover : ∀ y, y ∈ (C : Set X) ∨ ∃ t, e t = y
  inj : ∀ s t, e s = e t → s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

namespace FreeArc
variable [T2Space X] {C : CWComplex.Subcomplex (Set.univ : Set X)} {e : C(I,X)}

private theorem integral_cell (g : C(X,ℝ))
    (zero : ∀ x ∈ (C : Set X), Period.proj (g x) = 0)
    {n : ℕ} {i : RelCWComplex.cell (univ : Set X) n} (hi : i ∈ C.I n)
    {x y : X} (hx : x ∈ RelCWComplex.closedCell n i)
    (hy : y ∈ RelCWComplex.closedCell n i) : g x = g y := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  have h (t : Disk n) : Period.proj (g (characteristic i t)) = 0 :=
    zero _ (C.closedCell_subset_of_mem hi ⟨t.val,t.property,rfl⟩)
  exact Period.cover.const_of_comp (g.continuous.comp (characteristic i).continuous)
    (fun s t => (h s).trans (h t).symm) ⟨z,hz⟩ ⟨w,hw⟩

/-- Cut the complement by a closed condition on the real lift. -/
private def side (g : C(X,ℝ)) (zero : ∀ x ∈ (C : Set X), Period.proj (g x) = 0)
    (P : Set ℝ) (hp : IsClosed P) : CWComplex.Subcomplex (Set.univ : Set X) where
  carrier := (C : Set X) ∩ g ⁻¹' P
  «I» n := {i | i ∈ C.I n ∧ RelCWComplex.openCell n i ⊆ g ⁻¹' P}
  closed' := C.closed.inter (hp.preimage g.continuous)
  union' := by
    rw [Set.empty_union]
    apply Set.Subset.antisymm
    · apply iUnion_subset
      intro n
      apply iUnion_subset
      intro i
      exact subset_inter (C.openCell_subset_of_mem i.property.1) i.property.2
    · rintro x ⟨hx,hp'⟩
      rw [← CWComplex.Subcomplex.union (E := C)] at hx
      obtain ⟨n,hx⟩ := mem_iUnion.mp hx
      obtain ⟨i,hx⟩ := mem_iUnion.mp hx
      have all : RelCWComplex.openCell n i.val ⊆ g ⁻¹' P := by
        intro y hy
        have he := integral_cell g zero i.property
          (RelCWComplex.openCell_subset_closedCell _ _ hy)
          (RelCWComplex.openCell_subset_closedCell _ _ hx)
        change g y ∈ P
        rw [he]
        exact hp'
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨i.val,i.property,all⟩,hx⟩⟩

variable [CWComplex.Finite (Set.univ : Set X)]

theorem wind (h : FreeArc C e) :
    ∃ f : C(X,Period.Circle), (∀ x ∈ (C : Set X), f x = 0) ∧
      ∀ t, f (e t) = Period.proj t.val := by
  letI : CompactSpace X := isCompact_univ_iff.mp (CyclicTowers.CWStage.finite_compact univ)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp C.closed.isCompact
  let q : C(C ⊕ I,X) := ⟨Sum.elim Subtype.val e,
    continuous_sum_dom.mpr ⟨continuous_subtype_val,e.continuous⟩⟩
  let m : C(C ⊕ I,Period.Circle) := ⟨Sum.elim (fun _ => 0) (fun t => Period.proj t.val),
    continuous_sum_dom.mpr ⟨continuous_const,Period.cover.continuous.comp continuous_subtype_val⟩⟩
  have onto : Function.Surjective q := by
    intro x
    rcases h.cover x with hx|⟨t,rfl⟩
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨.inr t,rfl⟩
  have quotient : IsQuotientMap q := IsQuotientMap.of_surjective_continuous onto q.continuous
  have endpoint (t : I) (ht : t = 0 ∨ t = 1) : m (.inr t) = 0 := by
    rcases ht with rfl|rfl
    · exact AddCircle.coe_zero _
    · exact AddCircle.coe_period _
  have mixed (x : C) (t : I) (he : x.val = e t) : m (.inl x) = m (.inr t) :=
    (endpoint t ((h.attach t).mp (he ▸ x.property))).symm
  have fact : Function.FactorsThrough m q := by
    rintro (x|s) (y|t) he
    · rfl
    · exact mixed x t he
    · exact (mixed y s he.symm).symm
    · rcases h.inj s t he with rfl|⟨hs,ht⟩
      · rfl
      · exact (endpoint s hs).trans (endpoint t ht).symm
  have values := DFunLike.congr_fun (quotient.lift_comp m fact)
  exact ⟨quotient.lift m fact,fun x hx => values (.inl ⟨x,hx⟩),fun t => values (.inr t)⟩

theorem bridge (h : FreeArc C e)
    (lifts : ∀ f : C(X,AddCircle (1 : ℝ)), ∃ g : C(X,ℝ), ∀ z,
      (g z : AddCircle (1 : ℝ)) = f z) :
    ∃ A B, BridgeArc A B e := by
  obtain ⟨f,hC,he⟩ := h.wind
  obtain ⟨g,hg⟩ := lifts f
  let c := g (e 0)
  have zero (x : X) (hx : x ∈ (C : Set X)) : Period.proj (g x) = 0 :=
    (hg x).trans (hC x hx)
  have hc : Period.proj c = 0 := zero _ ((h.attach 0).mpr (.inl rfl))
  have onArc (t : I) : g (e t) = (t : ℝ) + c := by
    have same : Period.proj ∘ (g ∘ e) = Period.proj ∘ (fun u : I => (u : ℝ) + c) := by
      funext u
      change (↑(g (e u)) : AddCircle (1 : ℝ)) = ↑((u : ℝ) + c)
      rw [hg,he,AddCircle.coe_add]
      change Period.proj u.val = Period.proj u.val + Period.proj c
      rw [hc,add_zero]
    have same0 : (g ∘ e) 0 = (0 : I).val + c := by simp [c]
    exact congrFun (Period.cover.eq_of_comp_eq (g.continuous.comp e.continuous)
      (continuous_subtype_val.add continuous_const) same 0 same0) t
  let A := side g zero {y : ℝ | y = c} (isClosed_eq continuous_id continuous_const)
  let B := side g zero {y : ℝ | 1 ≤ |y-c|}
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  refine ⟨A,B,?_,?_,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro x ha hb
    have eq : g x = c := ha.2
    have le : 1 ≤ |g x - c| := hb.2
    norm_num [eq] at le
  · intro s t eq
    have ht := congrArg g eq
    rw [onArc,onArc] at ht
    exact Subtype.ext (add_right_cancel ht)
  · intro t
    change (e t ∈ (C : Set X) ∧ g (e t) = c) ↔ t = 0
    rw [h.attach,onArc]
    constructor
    · rintro ⟨_,eq⟩
      exact Subtype.ext (add_right_cancel (eq.trans (zero_add c).symm))
    · rintro rfl
      simp
  · intro t
    change (e t ∈ (C : Set X) ∧ 1 ≤ |g (e t) - c|) ↔ t = 1
    rw [h.attach,onArc,add_sub_cancel_right]
    constructor
    · rintro ⟨ht,le⟩
      rcases ht with rfl|rfl
      · norm_num at le
      · rfl
    · rintro rfl
      simp
  · intro x
    rcases h.cover x with hx|ht
    · by_cases eq : g x = c
      · exact .inl ⟨hx,eq⟩
      obtain ⟨n,hn⟩ := Period.integral ((zero _ hx).trans hc.symm)
      have hn0 : n ≠ 0 := by
        intro hz
        rw [hz,Int.cast_zero] at hn
        exact eq (sub_eq_zero.mp hn.symm)
      have le : 1 ≤ |g x - c| := by
        rw [← hn,← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hn0
      exact .inr (.inl ⟨hx,le⟩)
    · exact .inr (.inr ht)

end FreeArc
end WhiteheadDirect
