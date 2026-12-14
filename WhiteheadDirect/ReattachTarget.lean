import WhiteheadDirect.Reattach
import WhiteheadDirect.ReattachMarked

/-!
# Reattachment on the marked target

Transfer each prescribed circle to the one-skeleton of the marked CW
structure, reattach there, and transport the old bouquet to the resulting
lower space. The disk enumeration is restored to the original face set.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

def Rose.Bouquet.transport {X Y L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (b : Rose.Bouquet L x) (f : X ≃ₜ Y) : Rose.Bouquet L (f x) where
  edge l := (b.edge l).map f.continuous
  away l t h := b.away l t (f.injective h)
  disjoint i j s t hs h := b.disjoint i j s t (fun h => hs (congrArg f h)) (f.injective h)
  quotient := by
    let q := Sum.elim (fun _ : Unit => x) (fun p : Σ _ : L, I => b.edge p.1 p.2)
    have hq : IsQuotientMap q := b.quotient
    convert! f.isQuotientMap.comp hq using 1
    funext p
    cases p <;> rfl

namespace Model.TargetData

def labelDisks {X J K : Type*} [TopologicalSpace X] [T2Space X] [Finite J]
    (a : Attachment X K 2) [CompactSpace a.lower] (e : J ≃ K) :
    Attachment X J 2 where
  lower := a.lower
  closed_lower := a.closed_lower
  chart i := a.chart (e i)
  boundary i := a.boundary (e i)
  interior i := a.interior (e i)
  disjoint i j z w hz hw h :=
    (a.disjoint (e i) (e j) z w hz hw h).imp_left fun he => e.injective he
  quotient := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_subtype_val,
        continuous_sigma fun j => (a.chart (e j)).continuous⟩)
    intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with y|⟨j,z⟩
    · exact ⟨.inl y,rfl⟩
    · obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨.inr ⟨i,z⟩,rfl⟩

attribute [local instance] Stage.internal

theorem newTarget {m : Model.{u}} (T : TargetData m)
    (r : Fin m.faces → C(Period.S,T.disks.lower)) : Nonempty (T.NewTarget r) := by
  let q (j : RelCWComplex.cell T.markedStage.carrier 2) :=
    T.markedMap.comp (r (T.markedFaces.symm j))
  obtain ⟨S⟩ := reattach T.markedStage T.markedFinite q
  let b := T.markedHomeo.trans S.base
  letI : CompactSpace T.disks.lower := T.marking.b.quotient.surjective.compactSpace
    T.marking.b.quotient.continuous
  letI : CompactSpace S.disks.lower := b.surjective.compactSpace b.continuous
  refine ⟨{
    stage := S.stage
    finite := S.finite
    tv := (Nat.card_congr S.vertices.symm).trans T.markedVertex
    te := (Nat.card_congr (T.markedEdges.trans S.edges).symm).trans (Nat.card_fin _)
    tj := (Nat.card_congr (T.markedFaces.trans S.faces).symm).trans (Nat.card_fin _)
    disks := labelDisks S.disks T.markedFaces
    base := b
    attach := ?_
    b := T.marking.b.transport b
    edge := fun _ _ => rfl }⟩
  intro j s
  refine (S.attach (T.markedFaces j) s).trans ?_
  change b (r (T.markedFaces.symm (T.markedFaces j)) s) = b (r j s)
  rw [Equiv.symm_apply_apply]

end Model.TargetData
end WhiteheadDirect
