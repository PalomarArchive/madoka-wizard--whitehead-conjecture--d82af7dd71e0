import WhiteheadDirect.PivotTargetEdges
import WhiteheadDirect.PivotScale
import WhiteheadDirect.PlanDrop

/-!
# Projections of the common expanded target

One map collapses the connecting edge and recovers the old bouquet.
The other collapses the old pivot edge. The surviving joining edge has
the orientation of the pivot direction. Both maps use the same disk
time changes as the corresponding projections of the source.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs) (H : Finset (Fin m.dirs))
    (ess : m.Essential) (hi : i ∈ H) (ho : m.X.opp i ∉ H) (mat : Matching m.X i H)
    (T : (P.expandTarget H ess).Space.{u}) (N : (P.finalPlan i H ess hi ho mat).Space.{u})

theorem leftTarget (d : Scale (P.expandWords H) (m.oldKeep H)) :
    ∃ r : C(T.A.stage.carrier,m.tgt.carrier), ForestCollapse r ∧
      (∀ j z, r (T.A.disks.chart j z) = P.tgt.disks.chart j (Pause.phi (d.time j) z)) ∧
      ∀ l t, r (T.A.base (T.G.path l t)).val =
        (match l with
        | .inl a => (P.tgt.marking.b.edge a t).val
        | .inr _ => P.tgt.marking.pt.val) := by
  letI : CompactSpace P.tgt.disks.lower := Rose.compact_graph P.tgt.marking.b
  let F := P.tgt.marking.b.asGraph (fun _ => true)
  obtain ⟨g⟩ := (m.baseOld H).map T.G F
  let f : C(T.G.space,P.tgt.disks.lower) := g.f
  have keep (l t) : f (T.G.path (.inl l) t) = P.tgt.marking.b.edge l t := by
    refine (g.keep ⟨.inl l,m.baseOld_mem_inl H l⟩ t).trans ?_
    exact P.tgt.marking.b.asGraph_path (fun _ => true) l t
  have erase (u : Unit) (t : I) : f (T.G.path (.inr u) t) = P.tgt.marking.pt :=
    g.erase ⟨.inr u,m.baseOld_mem_inr H u⟩ t
  obtain ⟨r,low,chart,forest⟩ := T.drop g P.tgt.disks (Homeomorph.refl _)
    (Equiv.refl _) (m.oldKeep H) d.time d.ne d.mono d.zero d.one d.scale
    (by
      rintro (p|p) k hk gone
      · cases gone
      · exact m.baseOld_mem_inr H ())
    (by
      intro j k p u v word hp t s time
      obtain ⟨q,x,y,rfl,hq,ht⟩ := keep_interval _ (P.old_list H ess j) p u v word hp t s time
      exact P.leftRetained H ess T f keep j q x y hq t s ht)
    (fun j s t h => (P.tgt.marking.sides j s t h).trans
      (P.tgt.marking.sides j 0 0 (.inl rfl)).symm)
  refine ⟨r,forest,fun j z => chart ⟨j,(0 : Fin 1)⟩ z,?_⟩
  rintro (l|u) t
  · exact (low _).trans (congrArg Subtype.val (keep l t))
  · exact (low _).trans (congrArg Subtype.val (erase u t))

theorem rightTarget (d : Scale (P.expandWords H) (m.newKeep i H)) :
    ∃ r : C(T.A.stage.carrier,N.B.stage.carrier), ForestCollapse r ∧
      (∀ j z, r (T.A.disks.chart j z) = N.B.disks.chart j (Pause.phi (d.time j) z)) ∧
      ∀ l t, r (T.A.base (T.G.path l t)).val =
        (match l with
        | .inl a => if a = m.X.letter i then N.B.pt.val else (N.B.b.edge a t).val
        | .inr _ => (N.B.b.edge (m.X.letter i) (if (m.X.direction i).2 then t else σ t)).val) := by
  letI : CompactSpace N.B.disks.lower := Rose.compact_graph N.B.b
  let sign (l : Fin m.letters) := if l = m.X.letter i then (m.X.direction i).2 else true
  let F := N.B.b.asGraph sign
  obtain ⟨g⟩ := (m.baseNew i H hi ho).map T.G F
  let f : C(T.G.space,N.B.disks.lower) := g.f
  have keep (l) (hl : l ≠ m.X.letter i) (t) :
      f (T.G.path (.inl l) t) = N.B.b.edge l t := by
    have ne := mt (m.baseNew_mem_inl i H hi ho l).mp hl
    refine (g.keep ⟨.inl l,ne⟩ t).trans ?_
    change (N.B.b.asGraph sign).path l t = _
    rw [Rose.Bouquet.asGraph_path]
    simp [sign,hl]
    rfl
  have join (t) : f (T.G.path (.inr ()) t) =
      N.B.b.edge (m.X.letter i) (if (m.X.direction i).2 then t else σ t) := by
    refine (g.keep ⟨.inr (),m.baseNew_mem_inr i H hi ho ()⟩ t).trans ?_
    change (N.B.b.asGraph sign).path (m.X.letter i) t = _
    rw [Rose.Bouquet.asGraph_path]
    simp [sign]
    rfl
  have erase (t) : f (T.G.path (.inl (m.X.letter i)) t) = N.B.pt :=
    g.erase ⟨_,(m.baseNew_mem_inl i H hi ho _).mpr rfl⟩ t
  obtain ⟨r,low,chart,forest⟩ := T.drop g N.B.disks (Homeomorph.refl _)
    (Equiv.refl _) (m.newKeep i H) d.time d.ne d.mono d.zero d.one d.scale
    (by
      rintro (p|p) k hk gone
      · exact (m.baseNew_mem_inl i H hi ho _).mpr (by simpa [newKeep] using gone)
      · cases gone)
    (by
      intro j k p u v word hp t s time
      obtain ⟨q,x,y,rfl,hq,ht⟩ := keep_interval _ (P.new_list i H ess j) p u v word hp t s time
      exact P.rightRetained i H ess hi ho mat T N f keep join j q x y hq t s ht)
    (fun j s t h => (N.B.sides j s t h).trans (N.B.sides j 0 0 (.inl rfl)).symm)
  refine ⟨r,forest,fun j z => chart ⟨j,(0 : Fin 1)⟩ z,?_⟩
  rintro (l|⟨⟩) t
  · change _ = if l = m.X.letter i then _ else _
    by_cases h : l = m.X.letter i
    · subst l
      rw [if_pos rfl]
      exact (low _).trans (congrArg Subtype.val (erase t))
    · rw [if_neg h]
      exact (low _).trans (congrArg Subtype.val (keep l h t))
  · exact (low _).trans (congrArg Subtype.val (join t))

end WhiteheadDirect.Model.Polygon
