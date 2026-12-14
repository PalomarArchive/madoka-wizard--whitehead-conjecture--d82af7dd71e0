import WhiteheadDirect.WordRoseLoop
import WhiteheadDirect.ReattachTarget

/-!
# Realizing word loops on a compact quotient

Read back the disks on any homeomorphic copy of the adjunction space.
This permits lifting to the ambient universe and passing to a stage
carrier without changing any parameter value.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.WordRose
open Rose Reattachment
universe u

variable {J L G : Type} [TopologicalSpace G] {x : G}
    {X : Type u} [TopologicalSpace X] [T2Space X]

structure Presentation (X : Type u) [TopologicalSpace X] (w : J → List (L × Bool)) where
  disks : Attachment X J 2
  marking : Marking disks (relator w)
  interval : spells marking.b w marking.loop

variable [Finite J] [CompactSpace G] {p : J → Path x x}

def realizeWords (b : Bouquet L x) (w : J → List (L × Bool)) (ne : ∀ j, w j ≠ [])
    (sp : spells b w p) (R : Realization (rim p)) (e : R.space ≃ₜ X) :
    Presentation X w := by
  let f : C(G,X) := ⟨fun y => e (R.incl y),e.continuous.comp R.incl.continuous⟩
  let g (j : J) : C(Disk 2,X) :=
    ⟨fun z => e (R.disk j z),e.continuous.comp (R.disk j).continuous⟩
  have hc : IsCompact (range f) := isCompact_range f.continuous
  letI : CompactSpace (range f) := isCompact_iff_compactSpace.mp hc
  have bd (j : J) (z : Period.S) : g j (CyclicTowers.DiskHEP.boundaryInclusion 2 z) =
      f (rim p j z) := congrArg e (R.boundary j z)
  let a : Attachment X J 2 := {
    lower := range f
    closed_lower := hc.isClosed
    chart := g
    boundary := by
      intro j z hz
      let s : Period.S := ⟨z.val,by rwa [mem_sphere,dist_zero_right]⟩
      exact ⟨rim p j s,(bd j s).symm⟩
    interior := by
      rintro j z hz ⟨y,hy⟩
      exact R.separate j z hz y (e.injective hy.symm)
    disjoint := fun j k z w hz _ he => R.unique j z hz k w (e.injective he)
    quotient := by
      refine IsQuotientMap.of_surjective_continuous ?_
        (continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_sigma fun j => (g j).continuous⟩)
      intro y
      obtain ⟨v,rfl⟩ := e.surjective y
      rcases R.cover v with ⟨u,rfl⟩|⟨j,z,rfl⟩
      · exact ⟨.inl ⟨f u,mem_range_self u⟩,rfl⟩
      · exact ⟨.inr ⟨j,z⟩,rfl⟩ }
  let h : G ≃ₜ a.lower := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective f (e.injective.comp R.injective)) (f.continuous.subtype_mk _)
  let c := b.transport h
  let q (j : J) := (p j).map h.continuous
  have sq : spells c w q := fun j l u v hw t s ht => congrArg h (sp j l u v hw t s ht)
  refine ⟨a,⟨h x,c,q,reads c w ne q sq,?_,?_⟩,sq⟩
  · intro j s
    let z : Period.S := ⟨_,rimSlide_mem s 0 (.inr (.inr (.inr rfl)))⟩
    exact (bd j z).trans (congrArg f (newRim_bottom (strip p) (closed p) j s z rfl))
  · intro j s r side
    let z : Period.S := ⟨_,rimSlide_mem s r
      (side.imp_right fun h => h.imp_right Or.inl)⟩
    exact (bd j z).trans (congrArg f
      ((newRim_sides (strip p) (closed p) j s r z rfl side).trans (p j).source))

end WhiteheadDirect.WordRose
