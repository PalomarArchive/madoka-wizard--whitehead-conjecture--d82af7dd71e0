import WhiteheadDirect.SideRoseData

/-!
# The indexed target rose on a supported subcomplex

Retraction of the old bouquet gives based loops on the retained graph.
Their values on the original lower-space paths are unchanged. Hence
any compatible words in the new alphabet read exactly those loops.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.TargetData
universe u

variable {m : Model.{u}} (T : TargetData m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (h : Supported m.X F L)

section Relabel
variable {X : Type*} [TopologicalSpace X] [T2Space X] {D E : Type} [Finite D]

def renumberDisks (a : Attachment X E 2) [CompactSpace a.lower] (e : D ≃ E) :
    Attachment X D 2 where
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
    obtain ⟨r,rfl⟩ := a.quotient.surjective x
    rcases r with y|⟨j,z⟩
    · exact ⟨.inl y,rfl⟩
    · obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨.inr ⟨i,z⟩,rfl⟩

def renumberBouquet {x : X} (b : Rose.Bouquet E x) (e : D ≃ E) :
    Rose.Bouquet D x where
  edge a := b.edge (e a)
  away a := b.away (e a)
  disjoint a c s t ne h :=
    (b.disjoint (e a) (e c) s t ne h).imp_left fun he => e.injective he
  quotient := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun a => (b.edge (e a)).continuous⟩)
    intro y
    obtain ⟨r,rfl⟩ := b.quotient.surjective y
    rcases r with u|⟨k,t⟩
    · exact ⟨.inl u,rfl⟩
    · obtain ⟨a,rfl⟩ := e.surjective k
      exact ⟨.inr ⟨a,t⟩,rfl⟩

end Relabel

open Rose
variable {J B : Type} (face : J ≃ ↥F) (letter : B ≃ ↥L)

theorem sideRose : Nonempty (T.SideRoseData F L h face letter) := by
  letI : Finite J := Finite.of_injective _ face.injective
  letI : Finite B := Finite.of_injective _ letter.injective
  let b := T.marking.bouquetPart F L
  let d := T.marking.attachmentPart F L (T.support F L h)
  letI : CompactSpace d.lower := b.quotient.surjective.compactSpace b.quotient.continuous
  let a := renumberDisks d face
  obtain ⟨g,hg,he,hl⟩ := T.marking.retractPart F L (T.support F L h)
  let p (j : J) : Path (T.marking.basePart F L) (T.marking.basePart F L) :=
    ((T.marking.loop (face j).val).map g.continuous).cast hg.symm hg.symm
  refine ⟨⟨a,T.marking.basePart F L,renumberBouquet b letter,p,
    ?_,?_,fun _ _ => rfl,fun _ _ => rfl,rfl,?_⟩⟩
  · intro j t
    exact Subtype.ext ((T.marking.bottom (face j).val t).trans (hl (face j) t).symm)
  · intro j s t side
    exact Subtype.ext (T.marking.sides (face j).val s t side)
  intro r compat j
  have hs : (FundamentalGroup.mapOfEq g hg).comp
      ((FreeGroup.lift fun l => cls (T.marking.b.edge l)).comp
        (FreeGroup.map (fun a => (letter a).val))) =
      FreeGroup.lift (fun a => cls (T.marking.edgePart F L (letter a))) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.map.of,
      FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,cls,FundamentalGroup.mapOfEq_apply]
    exact congrArg cls (Path.ext (funext (he (letter a))))
  have eq := DFunLike.congr_fun hs (r j)
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,compat,T.marking.reads,
    cls,FundamentalGroup.mapOfEq_apply] at eq
  exact eq.symm

end WhiteheadDirect.Model.TargetData
