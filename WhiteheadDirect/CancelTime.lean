import WhiteheadDirect.CancelSweep
import WhiteheadDirect.PolygonGraph

/-!
# Removing the pauses in the contracted loops

Every copy uses the same quotient of the parameter interval. In the
second half of the deformation the new parametrization is interpolated
with the old one. The two halves agree along the whole middle slice.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)

variable (T : Turn m) (j : Fin m.faces)

structure Track where
  H : Fin (m.X.k j) → C(I × I,m.src.carrier)
  closed : ∀ k t, H k (t,1) = H k (t,0)
  initial : ∀ k s, H k (0,s) = m.faceAt (P.face ⟨j,k⟩) (Rose.square s 0)
  natural : ∀ k l t s, m.f (H k (t,s)) = m.f (H l (t,s))
  graph : ∀ k t s, H k (t,s) ∈ EdgeMap.graph m.src.carrier
  finish : ∀ k a u v, (P.tgt.positions j).filter (m.erasePair T.p) = u ++ a :: v → ∀ t s : I,
    (s : ℝ) * (((P.tgt.positions j).filter (m.erasePair T.p)).length : ℝ) =
      (v.length : ℝ) + (t : ℝ) →
    H k (1,s) = m.walk P.src.edge (m.disks.endAt a k.val) t

open Period in
theorem track : Nonempty (P.Track T j) := by
  obtain ⟨D⟩ := P.sweep T j
  have ne := P.cancel_ne T.p T.inv j
  obtain ⟨g,hm,h0,h1,formula⟩ := pauseTime _ _ ne
  have onto : Function.Surjective g := by
    intro x
    obtain ⟨y,hy⟩ := Pause.mix_surjective g h0 h1 0 x
    exact ⟨y,(Pause.mix_bottom g y).symm.trans hy⟩
  have q := IsQuotientMap.of_surjective_continuous onto g.continuous
  let f (k : Fin (m.X.k j)) : C(I,m.src.carrier) :=
    ⟨fun x => D.H k (1,x),(D.H k).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have factor (k : Fin (m.X.k j)) : Function.FactorsThrough (f k) g :=
    pause_fibres _ (P.nonempty_word j) _ _ hm (fun a u v w t s => formula u a v w s t)
      (f k) (D.erased k)
  let d (k : Fin (m.X.k j)) := q.lift (f k) (factor k)
  have hd (k : Fin (m.X.k j)) (s : I) : d k (g s) = D.H k (1,s) :=
    DFunLike.congr_fun (q.lift_comp (f k) (factor k)) s
  let first (k : Fin (m.X.k j)) : C(I × I,m.src.carrier) :=
    ⟨fun z => D.H k (high z.1,z.2),(D.H k).continuous.comp
      ((continuous_high.comp continuous_fst).prodMk continuous_snd)⟩
  let last (k : Fin (m.X.k j)) : C(I × I,m.src.carrier) :=
    ⟨fun z => d k (Pause.mix g z.2 (low z.1)),(d k).continuous.comp
      (Pause.continuous_mix g continuous_snd (continuous_low.comp continuous_fst))⟩
  have meet (k : Fin (m.X.k j)) (z : I × I) (h : 2 * (z.1 : ℝ) = 1) :
      first k z = last k z := by
    have hh : high z.1 = 1 := Subtype.ext (by simp [high,h])
    have hl : low z.1 = 0 := Subtype.ext (by simp [low,h])
    change D.H k (high z.1,z.2) = d k (Pause.mix g z.2 (low z.1))
    rw [hh,hl,Pause.mix_bottom,hd]
  let H (k : Fin (m.X.k j)) : C(I × I,m.src.carrier) :=
    ⟨fun z => if 2 * (z.1 : ℝ) ≤ 1 then first k z else last k z,
      (first k).continuous.if_le (last k).continuous
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) continuous_const (meet k)⟩
  have val (k : Fin (m.X.k j)) (t s : I) : H k (t,s) =
      if 2 * (t : ℝ) ≤ 1 then D.H k (high t,s) else d k (Pause.mix g s (low t)) := rfl
  have endval (k : Fin (m.X.k j)) (s : I) : H k (1,s) = d k s := by
    have hl : low 1 = 1 := Subtype.ext (by norm_num [low])
    rw [val,if_neg (by norm_num),hl,Pause.mix_top]
  refine ⟨⟨H,?_,?_,?_,?_,?_⟩⟩
  · intro k t
    rw [val,val]
    split
    · exact D.closed _ _
    · rw [Pause.mix_one g h1,Pause.mix_zero g h0,← h1,← h0,hd,hd,D.closed]
  · intro k s
    have hh : high 0 = 0 := Subtype.ext (by norm_num [high])
    rw [val,if_pos (by norm_num),hh,D.initial]
  · intro k l t s
    rw [val,val]
    split
    · exact D.natural _ _ _ _
    · obtain ⟨x,hx⟩ := onto (Pause.mix g s (low t))
      rw [← hx,hd,hd,D.natural k l]
  · intro k t s
    rw [val]
    split
    · exact D.graph _ _ _
    · obtain ⟨x,hx⟩ := onto (Pause.mix g s (low t))
      rw [← hx,hd]
      exact D.graph _ _ _
  · intro k a u v w t s time
    obtain ⟨ha,x,y,old,tail⟩ := filter_split _ _ _ _ _ w
    obtain ⟨r,hr⟩ := time_exists _ _ _ _ old t
    have eq := formula x a y old r t hr
    rw [tail,if_pos ha] at eq
    have pos : 0 < (((P.tgt.positions j).filter (m.erasePair T.p)).length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_iff.mpr ne)
    have hs : s = g r := Subtype.ext (mul_right_cancel₀ pos.ne' (time.trans eq.symm))
    rw [hs,endval,hd,D.val k a x y old 1 r t hr]
    simp only [Turn.strip,ContinuousMap.comp_apply,T.clip_keep a ha]

end WhiteheadDirect.Model.Polygon
