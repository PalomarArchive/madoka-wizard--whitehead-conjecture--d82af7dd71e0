import WhiteheadDirect.NerveAmbient
import WhiteheadDirect.NerveBased
import WhiteheadDirect.NerveHomeo
import WhiteheadDirect.NerveLift
import WhiteheadDirect.PlanPoint
import WhiteheadDirect.PolygonalRules

/-!
# Initial normalization for finite triangular targets

Start with a homotopy factorization through a two-dimensional nerve.
The only assumption on its presentation is the ambient condition on
all triangle relators, before restricting to the image. No information
about a decomposition or a presentation of the source is required.
-/
open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect
universe u

namespace Nerve
variable {Y : Type*} {J : Type} [Fintype J] [LinearOrder J]
    {U : J → Set Y} {A B : Stage.{u}}

theorem normalize_map {Z : Type*} [TopologicalSpace Z] (neU : ∀ j, (U j).Nonempty) (two : Two U)
    (amb : Ambient.{u} (relation U)) (fa : CWComplex.Finite A.carrier)
    (ca : ConnectedSpace A.carrier) (f : C(A.carrier,Z))
    (hf : ¬ f.Nullhomotopic) (a : C(A.carrier,Nerve U)) (b : C(Nerve U,Z))
    (ha : f.Homotopic (b.comp a)) :
    ∃ m : Model.{u}, m.Marked ∧ ∃ (p : C(A.carrier,m.src.carrier))
      (r : C(m.tgt.carrier,Z)), SourceProjection (A := A) (B := m.src) p ∧
        f.Homotopic (r.comp (m.f.comp p)) := by
  letI : CompactSpace A.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  letI := A.localPathConnected
  letI : PathConnectedSpace A.carrier := .of_locallyPathConnectedSpace
  obtain ⟨n,V,φ,g,C,R,hom⟩ := factor a
  letI := R.connected
  obtain ⟨i,_⟩ := cover V (Classical.arbitrary (Nerve V))
  letI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨S,points⟩ := C.plan.space_based.{u}
  obtain ⟨D⟩ := C.charts S R.ne
  let e := D.homeo (C.two two)
  have sc := e.symm.surjective.connectedSpace e.symm.continuous
  let p : C(A.carrier,S.A.stage.carrier) := ⟨fun x => e.symm (g x),
    e.symm.continuous.comp g.continuous⟩
  have ep (x) : e (p x) = g x := e.apply_symm_apply _
  have geo : D.map.comp p = g := ContinuousMap.ext ep
  obtain ⟨r,hr⟩ := C.based_factor S R.ne neU D points b
  have step : f.Homotopic (b.comp (C.push.comp g)) := ha.trans ((ContinuousMap.Homotopic.refl b).comp hom)
  rw [← geo] at step
  have comm : f.Homotopic (r.comp (S.f.comp p)) := step.trans (hr.comp (.refl p))
  obtain ⟨edge⟩ := S.hasEdge (essential_of_factor p r comm hf)
  obtain ⟨idx⟩ := C.plan.index
  exact ⟨idx.model S sc edge,idx.marked S sc edge (C.ambient amb),
    p,r,.epi p (R.epi.change e p ep),comm⟩

theorem normalize (neU : ∀ j, (U j).Nonempty) (two : Two U)
    (amb : Ambient.{u} (relation U)) (fa : CWComplex.Finite A.carrier)
    (ca : ConnectedSpace A.carrier) (f : C(A.carrier,B.carrier))
    (hf : ¬ f.Nullhomotopic) (a : C(A.carrier,Nerve U)) (b : C(Nerve U,B.carrier))
    (ha : f.Homotopic (b.comp a)) :
    ∃ m : Model.{u}, m.Marked ∧ m.NormalForm A B f :=
  normalize_map (A := A) neU two amb fa ca f hf a b ha

end Nerve

/-- A sufficient target-only hypothesis. The maps are independent of
the source, the essential map and the later minimization. -/
def TriangularTarget (B : Stage.{u}) : Prop :=
  ∃ (Y K : Type) (_ : Fintype K) (_ : LinearOrder K) (U : K → Set Y),
    (∀ i, (U i).Nonempty) ∧ Nerve.Two U ∧ Ambient.{u} (Nerve.relation U) ∧
    ∃ (a : C(B.carrier,Nerve U)) (b : C(Nerve U,B.carrier)),
      (b.comp a).Homotopic (ContinuousMap.id _)

theorem TriangularTarget.normalize {B A : Stage.{u}} (t : TriangularTarget B)
    (fa : CWComplex.Finite A.carrier) (ca : ConnectedSpace A.carrier)
    (f : C(A.carrier,B.carrier)) (hf : ¬ f.Nullhomotopic) :
    ∃ m : Model.{u}, m.Marked ∧ m.NormalForm A B f := by
  obtain ⟨_,_,_,_,_,ne,two,amb,a,b,h⟩ := t
  exact Nerve.normalize ne two amb fa ca f hf (a.comp f) b (h.symm.comp (.refl f))

def TriangularTargets : Prop :=
  ∀ B : Stage.{u}, IsSubcomplexOfContractible B → CWComplex.Finite B.carrier → TriangularTarget B

theorem TriangularTargets.construction (h : TriangularTargets.{u}) :
    PolygonalConstruction.{u} where
  normalize B hb fb _ := (h B hb fb).normalize

theorem TriangularTargets.rules (h : TriangularTargets.{u}) :
    PolygonalRules Model.Marked.{u} := h.construction.rules

theorem TriangularTargets.direct (h : TriangularTargets.{u}) (coef : Coefficients) :
    DirectTheorem.{u} := h.construction.direct coef

end WhiteheadDirect
