module

public import WhiteheadDirect.VertexEnds
public import WhiteheadDirect.ShortIntervals

/-!
# Numbering the actual endpoints of the one-cells

Different numbered vertices give different points of the space. This
lets us infer the combinatorial joins from equalities on disk boundaries.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

structure GraphIndex (A : Stage.{u}) (V E : Type) where
  vert : V ≃ RelCWComplex.cell A.carrier 0
  edge : E ≃ RelCWComplex.cell A.carrier 1

namespace GraphIndex
variable {A : Stage.{u}} {V E : Type} (G : GraphIndex A V E)

def point (v : V) : A.carrier := (EdgeMap.point (X := A.carrier) (G.vert v)).val
def walk (a : E × Bool) : C(I,A.carrier) :=
  EdgeMap.oriented (X := A.carrier) (G.edge a.1) a.2

def vertex (a : E × Bool) : V :=
  G.vert.symm (if a.2 then EdgeMap.left (X := A.carrier) (G.edge a.1)
    else EdgeMap.right (X := A.carrier) (G.edge a.1))

theorem starts (a : E × Bool) : G.walk a 0 = G.point (G.vertex a) := by
  rcases a with ⟨e,b⟩
  unfold walk point vertex
  rw [G.vert.apply_symm_apply]
  cases b <;> simp
  · exact EdgeMap.path_one (X := A.carrier) (G.edge e)
  · exact EdgeMap.path_zero (X := A.carrier) (G.edge e)

theorem ends (a : E × Bool) : G.walk a 1 = G.point (G.vertex (reverseEnd a)) :=
  (EdgeMap.oriented_reverse (X := A.carrier) (G.edge a.1) a.2).symm.trans (G.starts (reverseEnd a))

theorem point_injective : Function.Injective G.point := by
  intro v w he
  apply G.vert.injective
  have mem (i : V) : G.point i ∈ RelCWComplex.openCell (C := (univ : Set A.carrier)) 0 (G.vert i) :=
    RelCWComplex.map_zero_mem_openCell (C := (univ : Set A.carrier)) 0 (G.vert i)
  have eq := RelCWComplex.eq_of_not_disjoint_openCell
    (C := (univ : Set A.carrier)) (Set.not_disjoint_iff.mpr
      ⟨G.point v,mem v,Set.mem_of_eq_of_mem he (mem w)⟩)
  exact eq_of_heq (Sigma.mk.inj eq).2

theorem onto (hf : CWComplex.Finite A.carrier) (hc : ConnectedSpace A.carrier) (e : E) :
    Function.Surjective G.vertex := by
  let : CWComplex.Finite (univ : Set A.carrier) := Model.finite_internal A hf
  intro v
  obtain ⟨i,b,he⟩ := EdgeMap.vertex_incident (X := A.carrier) A.dim (G.edge e) (G.vert v)
  obtain ⟨a,rfl⟩ := G.edge.surjective i
  exact ⟨(a,b),G.point_injective ((G.starts (a,b)).symm.trans he)⟩

end GraphIndex
end WhiteheadDirect
