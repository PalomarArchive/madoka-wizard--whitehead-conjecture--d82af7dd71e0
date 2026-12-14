import WhiteheadDirect.NerveNormal
import WhiteheadDirect.MeshAmbient
import WhiteheadDirect.MeshSmall
import Mathlib.SetTheory.Cardinal.Order

/-!
# Normalization using only topological data in the ambient space

A finite nerve dominated by an ambient cover on vertices and simplices
inherits the dimension bound and an acyclic ambient presentation. The
ambient vertex set may be infinite. An arbitrary well-order on it
fixes orientations, with the induced order on the smaller nerve.
-/
open Set Topology CyclicTowers.Topology
namespace WhiteheadDirect
universe u

variable {X J : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X] [ContractibleSpace X]
    {V : J → Set X} {Y K : Type} [Fintype K] {B : Stage.{u}}

theorem Mesh.Cover.target (m : Mesh.Cover V)
    (U : K → Set Y) (ne : ∀ i, (U i).Nonempty)
    (φ : K → J) (inj : Function.Injective φ)
    (refines : ∀ x, ∃ y, ∀ i, x ∈ U i → y ∈ V (φ i))
    (p : C(B.carrier,Nerve U)) (q : C(Nerve U,B.carrier))
    (h : (q.comp p).Homotopic (ContinuousMap.id _)) : TriangularTarget B := by
  classical
  letI : LinearOrder J := linearOrderOfSTO WellOrderingRel
  letI := Mesh.order φ inj
  exact ⟨Y,K,_,_,U,ne,Mesh.two U V m.two φ inj refines,
    m.presentation U φ (Mesh.strict φ inj) refines,p,q,h⟩

end WhiteheadDirect
