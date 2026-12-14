import WhiteheadDirect.ConseqCorrection
import WhiteheadDirect.RoseGraph

/-!
A concrete Hausdorff space for a presentation. In the first coordinate
the bottom loop is scaled to zero at the top. Each disk has its own
additional coordinate, zero on the rim, which recovers every interior
point. This gives a quotient description by compactness, including the
empty presentation.
-/
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose
universe u

namespace Embed
open TwoSphere
variable {L : Type} [DecidableEq L]

abbrev Plane (L : Type) := L → ℝ × ℝ
abbrev Space (L : Type) := ULift.{u} (Plane L × (L → ℝ × V))

def axisMap (B : Set (Plane L)) : C(B,Space.{u} L) :=
  ⟨fun y => ⟨y.val,0⟩,continuous_uliftUp.comp (continuous_subtype_val.prodMk continuous_const)⟩

variable {B : Set (Plane L)} {x : B} (p : L → Path x x)

def surface (j : L) : C(Disk 2,Space.{u} L) where
  toFun z := ⟨(1 - (Vt z : ℝ)) • (p j (U z)).val,
    fun k => if k = j then (1 - ‖z.val‖, (1 - ‖z.val‖) • z.val) else 0⟩
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.prodMk ?_ (continuous_pi fun k => ?_))
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_Vt)).smul
        (continuous_subtype_val.comp ((p j).continuous.comp continuous_U))
    · by_cases hk : k = j
      · simp only [hk,if_true]
        have c := continuous_norm.comp (continuous_subtype_val (p := fun v : V => v ∈ closedBall 0 1))
        exact (continuous_const.sub c).prodMk ((continuous_const.sub c).smul continuous_subtype_val)
      · simp only [if_neg hk]
        exact continuous_const

theorem rim (j : L) (u v : I) (h : u = 0 ∨ u = 1 ∨ v = 0 ∨ v = 1) :
    surface.{u} p j (square u v) = (⟨(1 - (v : ℝ)) • (p j u).val,0⟩ : Space.{u} L) := by
  let w : Square 2 := fun i => if i = 0 then u else v
  have hw : w ∈ Cube.boundary (Fin 2) := by
    rcases h with h|h|h
    · exact ⟨0,Or.inl h⟩
    · exact ⟨0,Or.inr h⟩
    · exact ⟨1,h⟩
  have hnorm := pack_rim hw
  rw [mem_sphere,dist_zero_right] at hnorm
  change ‖(square u v).val‖ = 1 at hnorm
  have hu : U (square u v) = u := by rw [U,square,unpack_pack]; rfl
  have hv : Vt (square u v) = v := by rw [Vt,square,unpack_pack]; rfl
  apply ULift.ext
  change (_,_) = (_,_)
  simp [hu,hv,hnorm]
  funext k
  split <;> rfl

theorem bottom (j : L) (t : I) :
    surface.{u} p j (square t 0) = axisMap B (p j t) := by
  rw [rim p j t 0 (.inr (.inr (.inl rfl)))]
  simp [axisMap]

theorem sides (hx : x.val = 0) (j : L) (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 1) :
    surface.{u} p j (square s t) = axisMap B x := by
  rw [rim p j s t (by tauto)]
  rcases h with rfl|rfl|rfl <;> simp [hx,axisMap]

theorem inside (j : L) (z : Disk 2) (hz : ‖z.val‖ < 1) (y : B) :
    surface.{u} p j z ≠ axisMap B y := by
  intro he
  have h := congrArg (fun w : Space.{u} L => (w.down.2 j).1) he
  simp [surface,axisMap] at h
  linarith

theorem unique (j k : L) (z w : Disk 2) (hz : ‖z.val‖ < 1)
    (he : surface.{u} p j z = surface p k w) : j = k ∧ z = w := by
  have h := congrArg (fun v : Space.{u} L => v.down.2 j) he
  by_cases hj : j = k
  · subst k
    simp only [surface,ContinuousMap.coe_mk,if_true,Prod.mk.injEq] at h
    obtain ⟨h₁,h₂⟩ := h
    rw [← h₁] at h₂
    exact ⟨rfl,Subtype.ext (smul_right_injective _ (sub_ne_zero.mpr hz.ne') h₂)⟩
  · simp [surface,hj] at h
    exfalso
    linarith [h.1]

variable [Finite L] [CompactSpace B]

theorem attach (hx : x.val = 0) :
    ∃ (T : Set (Space.{u} L)) (a : Attachment T L 2) (e : C(B,a.lower)),
      Function.Bijective e ∧
      (∀ j t, a.chart j (square t 0) = (e (p j t)).val) ∧
      (∀ j s t, s = 0 ∨ s = 1 ∨ t = 1 → a.chart j (square s t) = (e x).val) ∧
      CompactSpace T := by
  let T : Set (Space.{u} L) := range (axisMap B) ∪ ⋃ j, range (surface p j)
  let f : C(B,T) := ⟨fun y => ⟨axisMap B y,Or.inl (mem_range_self y)⟩,
    (axisMap B).continuous.subtype_mk _⟩
  let g (j : L) : C(Disk 2,T) :=
    ⟨fun z => ⟨surface p j z,Or.inr (mem_iUnion.mpr ⟨j,mem_range_self z⟩)⟩,
      (surface p j).continuous.subtype_mk _⟩
  have hc : IsCompact (range f) := isCompact_range f.continuous
  letI : CompactSpace (range f) := isCompact_iff_compactSpace.mp hc
  have hb (j t) : g j (square t 0) = f (p j t) := Subtype.ext (bottom p j t)
  have hs (j s t) (h : s = 0 ∨ s = 1 ∨ t = 1) : g j (square s t) = f x :=
    Subtype.ext (sides p hx j s t h)
  let a : Attachment T L 2 := {
    lower := range f
    closed_lower := hc.isClosed
    chart := g
    boundary := by
      intro j z hz
      have h := boundary_square z hz
      rw [← square_uv z]
      rcases h with he|he
      · rw [he,hb]; exact mem_range_self _
      · rw [hs _ _ _ he]; exact mem_range_self _
    interior := by
      rintro j z hz ⟨y,hy⟩
      exact inside.{u} p j z hz y (congrArg Subtype.val hy.symm)
    disjoint := by
      intro j k z w hz _ he
      exact unique.{u} p j k z w hz (congrArg Subtype.val he)
    quotient := by
      refine IsQuotientMap.of_surjective_continuous ?_
        (continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_sigma fun j => (g j).continuous⟩)
      rintro ⟨y,(h|h)⟩
      · obtain ⟨v,rfl⟩ := h
        exact ⟨.inl ⟨f v,mem_range_self v⟩,rfl⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        obtain ⟨z,rfl⟩ := hj
        exact ⟨.inr ⟨j,z⟩,rfl⟩ }
  let e : C(B,a.lower) := ⟨fun y => ⟨f y,mem_range_self y⟩,f.continuous.subtype_mk _⟩
  refine ⟨T,a,e,⟨?_,?_⟩,hb,hs,isCompact_iff_compactSpace.mp ?_⟩
  · intro y z he
    exact Subtype.ext (congrArg (fun w : a.lower => w.val.val.down.1) he)
  · rintro ⟨_,y,rfl⟩
    exact ⟨y,rfl⟩
  · exact (isCompact_range (axisMap B).continuous).union
      (isCompact_iUnion fun j => isCompact_range (surface p j).continuous)

end Embed

theorem build (L : Type) [Finite L] (r : L → FreeGroup L) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CompactSpace X) (a : Attachment X L 2), Nonempty (Marking a r) := by
  classical
  obtain ⟨B,x,hx,⟨b⟩⟩ := graph L
  letI := compact_graph b
  let φ := FreeGroup.lift fun l => cls (b.edge l)
  have reps (j : L) : ∃ p : Path x x, cls p = φ (r j) := by
    obtain ⟨⟨p⟩⟩ := φ (r j)
    exact ⟨p,rfl⟩
  choose p hp using reps
  obtain ⟨T,a,e,⟨hi,hs⟩,hb,hr,hc⟩ := Embed.attach.{u} p hx
  let t (l : L) := (b.edge l).map e.continuous
  let d : Bouquet L (e x) := {
    edge := t
    away := fun l u h => b.away l u (hi h)
    disjoint := fun l k u v h he => b.disjoint l k u v
      (fun hh => h (congrArg e hh)) (hi he)
    quotient := by
      refine IsQuotientMap.of_surjective_continuous ?_
        (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun l => (t l).continuous⟩)
      intro y
      obtain ⟨z,rfl⟩ := hs y
      obtain ⟨w,rfl⟩ := b.quotient.surjective z
      cases w with
      | inl v => exact ⟨.inl v,rfl⟩
      | inr v => exact ⟨.inr v,rfl⟩ }
  have eq : FreeGroup.lift (fun l => cls (d.edge l)) = (FundamentalGroup.map e x).comp φ := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,show φ (FreeGroup.of l) = cls (b.edge l) from
      FreeGroup.lift_apply_of]
    rfl
  refine ⟨T,inferInstance,inferInstance,hc,a,⟨⟨e x,d,fun j => (p j).map e.continuous,?_,hb,hr⟩⟩⟩
  intro j
  rw [eq,MonoidHom.comp_apply,← hp]
  rfl

end WhiteheadDirect.Rose
