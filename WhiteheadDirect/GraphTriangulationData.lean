module

public import WhiteheadDirect.SimplicialSpace
public import WhiteheadDirect.EdgeMap

/-!
# A relative triangulation of a one-skeleton

Membership in the specified subset is detected by the vertices with
positive barycentric coordinates.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

structure GraphTriangulation (R : Set (EdgeMap.graph X)) where
  K : Type u
  L : Type u
  D : Simplices K L
  small : ∀ l, (D.face l).card ≤ 2
  e : EdgeMap.graph X ≃ₜ D.Space
  keep : Set K
  mem : ∀ y, y ∈ R ↔ ∀ i, e y ∈ D.star i → i ∈ keep

end WhiteheadDirect
