import WhiteheadDirect.DropIntervals
import WhiteheadDirect.ProjectDisks
import WhiteheadDirect.GraphDrop
import WhiteheadDirect.GraphForest
import WhiteheadDirect.Plan

/-!
# Dropping a matching of edges from a polygonal plan

The graph map determines the fibres. On every copy of a disk the common
change of parameter deletes the prescribed constant intervals, so the
same projection works on all lifts of a face. Its nontrivial fibres form
a disjoint family of closed edges in the actual CW structure.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Plan.Space
universe u v

attribute [local instance] Stage.internal

variable {V E L J R K V' E' : Type} [Finite E] {W : Plan V E L J R K}
    (S : W.Space.{u}) {v' : E' × Bool → V'} {F : GraphSpace.{v} V' E' v'}
    {D : GraphDrop W.vertex v'} {Y K' : Type*} [TopologicalSpace Y]

theorem drop (g : D.Map S.G F) (b : Attachment Y K' 2) (base : F.space ≃ₜ b.lower)
    (idx : K ≃ K') (keep : R → Bool) (time : J → C(I,I))
    (ne : ∀ j, (W.w j).filter keep ≠ []) (mono : ∀ j, Monotone (time j))
    (zero : ∀ j, time j 0 = 0) (one : ∀ j, time j 1 = 1)
    (scale : ∀ j (u : List R) (p : R) (v : List R), W.w j = u ++ p :: v → ∀ s t : I,
      (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
      (time j s : ℝ) * (((W.w j).filter keep).length : ℝ) =
        ((v.filter keep).length : ℝ) + (if keep p then (t : ℝ) else 0))
    (erased : ∀ p t, t < W.k (W.owner p) → keep p = false → (W.ends p t).1 ∈ D.R)
    (retain : ∀ j (k : Fin (W.k j)) p u v, W.w j = u ++ p :: v → keep p = true →
      ∀ t s : I, (s : ℝ) * (((W.w j).filter keep).length : ℝ) =
        ((v.filter keep).length : ℝ) + (t : ℝ) →
      b.chart (idx (W.face ⟨j,k⟩)) (Rose.square s 0) =
        (base (g.f (W.walk S.G (W.ends p k.val) t))).val)
    (sides : ∀ a s r, s = 0 ∨ s = 1 ∨ r = 1 →
      b.chart a (Rose.square s r) = b.chart a (Rose.square 0 0)) :
    ∃ q : C(S.A.stage.carrier,Y),
      (∀ x, q (S.A.base x).val = (base (g.f x)).val) ∧
      (∀ j z, q (S.A.disks.chart (W.face j) z) =
        b.chart (idx (W.face j)) (Pause.phi (time j.1) z)) ∧ ForestCollapse q := by
  classical
  let l : C(S.A.disks.lower,b.lower) := ⟨fun x => base (g.f (S.A.base.symm x)),
    base.continuous.comp (g.f.continuous.comp S.A.base.symm.continuous)⟩
  have lab (x : S.G.space) : l (S.A.base x) = base (g.f x) := by
    change base (g.f (S.A.base.symm (S.A.base x))) = _
    rw [S.A.base.symm_apply_apply]
  -- Only the restriction of this function to the lower space is used.
  let eval (a : K) (x : S.A.stage.carrier) : Y :=
    if h : x ∈ S.A.disks.lower then (l ⟨x,h⟩).val else b.chart (idx a) (Rose.square 0 0)
  have eval_base (a : K) (x : S.G.space) :
      eval a (S.A.base x).val = (base (g.f x)).val := by
    unfold eval
    rw [dif_pos (S.A.base x).property]
    exact congrArg Subtype.val (lab x)
  have bottom (j : J) (k : Fin (W.k j)) (s : I) :
      eval (W.face ⟨j,k⟩) (S.A.disks.chart (W.face ⟨j,k⟩) (Rose.square s 0)) =
      b.chart (idx (W.face ⟨j,k⟩)) (Rose.square (time j s) 0) := by
    refine dropIntervals _ keep (ne j) (time j) (mono j) (zero j) (one j) (scale j)
      (fun r => eval (W.face ⟨j,k⟩) (S.A.disks.chart (W.face ⟨j,k⟩) (Rose.square r 0)))
      (fun r => b.chart (idx (W.face ⟨j,k⟩)) (Rose.square r 0)) ?_ ?_ s
    · intro p u v w gone x y hx hx' hy hy'
      have own := (W.cycle.mem j p).mp (by simp [w])
      let e : D.R := ⟨(W.ends p k.val).1,erased p k.val (by rw [own]; exact k.isLt) gone⟩
      let tx : I := ⟨(x : ℝ) * (W.w j).length - v.length,
        sub_nonneg.mpr hx,sub_le_iff_le_add'.mpr hx'⟩
      let ty : I := ⟨(y : ℝ) * (W.w j).length - v.length,
        sub_nonneg.mpr hy,sub_le_iff_le_add'.mpr hy'⟩
      rw [S.bottom j k p u v w tx x (add_sub_cancel _ _).symm,
        S.bottom j k p u v w ty y (add_sub_cancel _ _).symm,eval_base,eval_base]
      exact congrArg (fun z => (base z).val) ((g.erase e _).trans (g.erase e _).symm)
    · intro p u v w kept t x r hx hr
      rw [S.bottom j k p u v w t x hx,eval_base,retain j k p u v w kept t r hr]
  let τ (a : K) := time (W.face.symm a).1
  have rim (a : K) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      b.chart (idx a) (Pause.phi (τ a) z) =
        (l ⟨S.A.disks.chart a z,S.A.disks.boundary a z hz⟩).val := by
    obtain ⟨⟨j,k⟩,rfl⟩ := W.face.surjective a
    have hτ : τ (W.face ⟨j,k⟩) = time j := by simp [τ]
    rw [hτ]
    have h := dropRim (time j) (zero j) (one j)
      (fun w => eval (W.face ⟨j,k⟩) (S.A.disks.chart (W.face ⟨j,k⟩) w))
      (b.chart (idx (W.face ⟨j,k⟩))) (bottom j k)
      (fun u v hs => congrArg (eval _) (S.sides _ u v hs)) (sides _) z hz
    refine h.symm.trans ?_
    unfold eval
    rw [dif_pos (S.A.disks.boundary _ _ hz)]
  obtain ⟨q,low,chart,sur,fibres⟩ := projectDisks S.A.disks b idx l τ
    (fun a => mono (W.face.symm a).1) (fun a => zero (W.face.symm a).1)
    (fun a => one (W.face.symm a).1) rim
  have onto : Function.Surjective l := by
    intro y
    obtain ⟨x,rfl⟩ := base.surjective y
    obtain ⟨z,rfl⟩ := g.onto x
    exact ⟨S.A.base z,lab z⟩
  refine ⟨q,fun x => (low _).trans (congrArg Subtype.val (lab x)),?_,
    S.A.forest q D.R D.matching (sur onto) ?_⟩
  · intro j z
    rw [chart]
    simp only [τ,Equiv.symm_apply_apply]
  · intro x y
    rw [fibres]
    constructor
    · rintro (he|⟨u,v,rfl,rfl,h⟩)
      · exact .inl he
      obtain ⟨x,rfl⟩ := S.A.base.surjective u
      obtain ⟨y,rfl⟩ := S.A.base.surjective v
      rw [lab,lab] at h
      rcases (g.fibres x y).mp (base.injective h) with rfl|⟨e,⟨t,rfl⟩,⟨r,rfl⟩⟩
      · exact .inl rfl
      · exact .inr ⟨e,⟨t,rfl⟩,⟨r,rfl⟩⟩
    · rintro (he|⟨e,⟨t,rfl⟩,⟨r,rfl⟩⟩)
      · exact .inl he
      exact .inr ⟨_,_,rfl,rfl,by rw [lab,lab,g.erase e,g.erase e]⟩

end WhiteheadDirect.Plan.Space
