import WhiteheadDirect.Moves
import WhiteheadDirect.Forest

/-!
# Projection from a common expansion

Two commuting squares based on a single expanded map suffice for a
change of marked model. Both projections on the source and only the
projection to the new target have to collapse forests.
-/

open Topology CyclicTowers.Topology
namespace WhiteheadDirect.Model

universe u

/-- A common finite expansion, specified entirely by maps, their
fibres and strictly commuting squares. -/
def Expansion (m n : Model.{u}) : Prop :=
  ∃ (A B : Stage.{u}) (_ : CWComplex.Finite A.carrier) (_ : CWComplex.Finite B.carrier)
    (p : C(A.carrier,m.src.carrier)) (q : C(A.carrier,n.src.carrier))
    (r : C(B.carrier,m.tgt.carrier)) (s : C(B.carrier,n.tgt.carrier))
    (g : C(A.carrier,B.carrier)),
    letI := A.internal
    letI := B.internal
    ForestCollapse p ∧ ForestCollapse q ∧ ForestCollapse s ∧
      m.f.comp p = r.comp g ∧ n.f.comp q = s.comp g

/-- Project the new model back to the original one by inverting the
two collapses leading to the new model up to homotopy. -/
theorem Expansion.projects {m n : Model.{u}} (w : Expansion m n) : Projects m n := by
  obtain ⟨A,B,ha,hb,p,q,r,s,g,hp,hq,hs,left,right⟩ := w
  letI := A.internal
  letI := B.internal
  letI : CWComplex.Finite (Set.univ : Set A.carrier) := finite_internal A ha
  letI : CWComplex.Finite (Set.univ : Set B.carrier) := finite_internal B hb
  obtain ⟨P,rfl⟩ := hp.equiv
  obtain ⟨Q,rfl⟩ := hq.equiv
  obtain ⟨S,rfl⟩ := hs.equiv
  refine ⟨Q.symm.trans P,r.comp S.invFun,?_⟩
  change ((m.f.comp P.toFun).comp Q.invFun).Homotopic _
  rw [left]
  have insert : (r.comp (g.comp Q.invFun)).Homotopic
      (r.comp ((S.invFun.comp S.toFun).comp (g.comp Q.invFun))) :=
    .comp (.refl r) (.comp S.left_inv.symm (.refl (g.comp Q.invFun)))
  apply insert.trans
  change ((r.comp S.invFun).comp ((S.toFun.comp g).comp Q.invFun)).Homotopic _
  rw [← right]
  exact (ContinuousMap.Homotopic.refl ((r.comp S.invFun).comp n.f)).comp Q.right_inv

end WhiteheadDirect.Model
