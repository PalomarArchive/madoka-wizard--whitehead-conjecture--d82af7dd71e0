import WhiteheadDirect.DropIntervals
import WhiteheadDirect.ProjectDisks
import WhiteheadDirect.GraphDrop
import WhiteheadDirect.GraphForest
import WhiteheadDirect.Plan

/-!
# Collapsing components of the erased edges in a polygonal plan

The graph map determines the fibres. On every copy of a disk the common
change of parameter deletes the prescribed constant intervals, so the
same projection works on all lifts of a face. The fibres are path
connected. When the edges have disjoint endpoints each nontrivial
fibre is a single closed edge.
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
        b.chart (idx (W.face j)) (Pause.phi (time j.1) z)) ∧
      Function.Surjective q ∧ PathConnectedFibres q ∧
      (Set.InjOn W.vertex {a | a.1 ∈ D.R} → ForestCollapse q) := by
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
    rw [dite_eq_left (S.A.base x).property]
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
    rw [dite_eq_left (S.A.disks.boundary _ _ hz)]
  obtain ⟨q,low,chart,sur,fibres⟩ := projectDisks S.A.disks b idx l τ
    (fun a => mono (W.face.symm a).1) (fun a => zero (W.face.symm a).1)
    (fun a => one (W.face.symm a).1) rim
  have onto : Function.Surjective l := by
    intro y
    obtain ⟨x,rfl⟩ := base.surjective y
    obtain ⟨z,rfl⟩ := g.onto x
    exact ⟨S.A.base z,lab z⟩
  let epath (e : D.R) : C(I,S.A.stage.carrier) :=
    ⟨fun t => (S.A.base (S.G.path e.val t)).val,
      continuous_subtype_val.comp (S.A.base.continuous.comp (S.G.path e.val).continuous)⟩
  have on_erased (e : D.R) (s t : I) : q (epath e s) = q (epath e t) := by
    rw [fibres]
    exact .inr ⟨S.A.base (S.G.path e.val s),S.A.base (S.G.path e.val t),
      rfl,rfl,by rw [lab,lab,g.erase e,g.erase e]⟩
  have generated (r : S.A.stage.carrier → S.A.stage.carrier → Prop) (hr : Equivalence r)
      (onEdge : ∀ (e : D.R) (s t : I), r (epath e s) (epath e t))
      (x y : S.A.stage.carrier) (h : q x = q y) : r x y := by
    rcases (fibres x y).mp h with rfl|⟨u,v,rfl,rfl,hl⟩
    · exact hr.refl _
    obtain ⟨x,rfl⟩ := S.A.base.surjective u
    obtain ⟨y,rfl⟩ := S.A.base.surjective v
    rw [lab,lab] at hl
    exact g.fibres (fun a b => r (S.A.base a).val (S.A.base b).val)
      ⟨fun _ => hr.refl _,fun h => hr.symm h,fun h k => hr.trans h k⟩
      onEdge x y (base.injective hl)
  refine ⟨q,fun x => (low _).trans (congrArg Subtype.val (lab x)),?_,sur onto,?_,?_⟩
  · intro j z
    rw [chart]
    simp only [τ,Equiv.symm_apply_apply]
  · intro x y he
    refine generated (fun a b => JoinedIn {z | q z = q a} a b) ?_ ?_ x y he
    · refine ⟨fun _ => JoinedIn.refl (by exact rfl),?_,?_⟩
      · intro a b h
        exact h.symm.mono (fun _ hz => Eq.trans hz (Eq.symm h.target_mem))
      · intro a b c h k
        exact h.trans (k.mono (fun _ hz => Eq.trans hz h.target_mem))
    · intro e s t
      let : ContractibleSpace I :=
        (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
      let p := PathConnectedSpace.somePath s t
      exact ⟨p.map (epath e).continuous,fun u => on_erased e (p u) s⟩
  · intro matching
    apply S.A.forest q D.R matching (sur onto)
    intro x y
    constructor
    · refine generated (fun a b => a = b ∨ ∃ e : D.R, a ∈ range (epath e) ∧ b ∈ range (epath e))
        ?_ (fun e s t => .inr ⟨e,⟨s,rfl⟩,⟨t,rfl⟩⟩) x y
      refine ⟨fun _ => .inl rfl,?_,?_⟩
      · rintro a b (rfl|⟨e,ha,hb⟩)
        · exact .inl rfl
        · exact .inr ⟨e,hb,ha⟩
      · rintro a b c (rfl|⟨e,ha,⟨s,rfl⟩⟩) h
        · exact h
        rcases h with rfl|⟨f,⟨t,ht⟩,hc⟩
        · exact .inr ⟨e,ha,⟨s,rfl⟩⟩
        have he : f = e := (S.G.matching_paths D.R matching f e t s
          (S.A.base.injective (Subtype.ext ht))).1
        subst f
        exact .inr ⟨e,ha,hc⟩
    · rintro (he|⟨e,⟨t,rfl⟩,⟨r,rfl⟩⟩)
      · exact congrArg q he
      exact on_erased e t r

end WhiteheadDirect.Plan.Space
