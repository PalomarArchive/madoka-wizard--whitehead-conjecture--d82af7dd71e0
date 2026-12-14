import WhiteheadDirect.CancelRim

/-!
# Reading the target after a cancellation

Use one lift of each surviving interval to compute its label. The
terminal track is closed, and its last edge ends at the old bouquet
point. This also handles a cancellation across the cut of the word.
-/

open Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} {P : Polygon m} {T : Turn m} (D : ∀ j, P.Track T j)

private theorem cancel_interval (j : Fin m.faces) (a : Fin m.positions)
    (u v : List (Fin m.positions))
    (word : (P.tgt.positions j).filter (m.erasePair T.p) = u ++ a :: v)
    (t s : I) (time : (s : ℝ) * (((P.tgt.positions j).filter (m.erasePair T.p)).length : ℝ) =
      (v.length : ℝ) + (t : ℝ)) :
    tgtH D j (1,s) = P.tgt.marking.b.edge (m.X.letter (m.W.start a))
      (if (m.X.direction (m.W.start a)).2 then t else unitInterval.symm t) := by
  let k : Fin (m.X.k j) := ⟨0,m.pos j⟩
  apply Subtype.ext
  rw [tgtH_val D j k,(D j).finish k a u v word t s time,P.src.reads,
    m.disks.labels a k.val (m.pos _),P.signed]

private theorem cancel_origin (j : Fin m.faces) :
    tgtH D j (1,0) = P.tgt.marking.pt := by
  obtain ⟨a,v,word⟩ := List.exists_cons_of_ne_nil (P.cancel_ne T.p T.inv j)
  rw [← tgtClosed D j 1,cancel_interval D j a [] v word 1 1 (by simp [word])]
  split
  · exact (P.tgt.marking.b.edge _).target
  · rw [unitInterval.symm_one]
    exact (P.tgt.marking.b.edge _).source

theorem cancel_base (B : P.tgt.NewTarget (tgtRim D)) :
    ∃ loop : Fin m.faces → Path (B.base P.tgt.marking.pt) (B.base P.tgt.marking.pt),
      (∀ j s, B.disks.chart j (Rose.square s 0) = (loop j s).val) ∧
      (∀ j s r, s = 0 ∨ s = 1 ∨ r = 1 →
        B.disks.chart j (Rose.square s r) = (B.base P.tgt.marking.pt).val) ∧
      (∀ j a u v, (P.tgt.positions j).filter (m.erasePair T.p) = u ++ a :: v → ∀ t s : I,
        (s : ℝ) * (((P.tgt.positions j).filter (m.erasePair T.p)).length : ℝ) =
          (v.length : ℝ) + (t : ℝ) →
        loop j s = B.b.edge (m.X.letter (m.W.start a))
          (if (m.X.direction (m.W.start a)).2 then t else unitInterval.symm t)) := by
  let loop (j : Fin m.faces) : Path (B.base P.tgt.marking.pt) (B.base P.tgt.marking.pt) :=
    { toFun := fun s => B.base (tgtH D j (1,s))
      continuous_toFun := B.base.continuous.comp
        ((tgtH D j).continuous.comp (continuous_const.prodMk continuous_id))
      source' := congrArg B.base (cancel_origin D j)
      target' := congrArg B.base ((tgtClosed D j 1).trans (cancel_origin D j)) }
  refine ⟨loop,?_,?_,?_⟩
  · intro j s
    let z : Period.S := ⟨_,rimSlide_mem s 0 (.inr (.inr (.inr rfl)))⟩
    exact congrArg Subtype.val ((B.attach j z).trans (congrArg B.base
      (newRim_bottom (tgtH D) (tgtClosed D) j s z rfl)))
  · intro j s r side
    let z : Period.S := ⟨_,rimSlide_mem s r
      (side.imp_right fun h => h.imp_right Or.inl)⟩
    exact congrArg Subtype.val ((B.attach j z).trans (congrArg B.base
      ((newRim_sides (tgtH D) (tgtClosed D) j s r z rfl side).trans (cancel_origin D j))))
  · intro j a u v word t s time
    exact (congrArg B.base (cancel_interval D j a u v word t s time)).trans (B.edge _ _).symm

end WhiteheadDirect.Model.Polygon
