import WhiteheadDirect.PolygonalComplete
import WhiteheadDirect.Rational
import WhiteheadDirect.ConseqSpaces
import WhiteheadDirect.RoseSpace
import WhiteheadDirect.RoseCW

/-!
Theorems stated for ordinary Hausdorff CW complexes in dimension at most two.
The generic formulations separate the geometry and the group theorem.
The geometry is proved in PolygonalComplete. The application to the
identity-matrix theorem is in WhiteheadDirect.Whitehead.
-/
open Topology CyclicTowers.Topology
open scoped Topology.Homotopy
namespace WhiteheadDirect
universe u

/-- The presentation tests are available unconditionally, with their
own finite connected CW structure. -/
theorem presentation_spaces : Rose.Spaces.{u} := by
  intro L hL r _
  obtain ⟨X,t,hx,_,a,⟨m⟩⟩ := Rose.build.{u} L r
  obtain ⟨c,fin,two,conn⟩ := m.stage
  exact ⟨X,t,hx,c,a,⟨m⟩,fin,two,conn⟩

theorem NullMaps.locally_indicable {B : Stage.{u}} (h : NullMaps B) (x : B.carrier) :
    LocallyIndicable (FundamentalGroup B.carrier x) :=
  h.locallyIndicable_of_spaces presentation_spaces x

/-- Both conclusions for an aspherical ambient complex follow from the
finite-source map theorem. -/
theorem DirectTheorem.conclusions (h : DirectTheorem.{u}) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  h.whitehead_of_spaces hd hX S presentation_spaces

/-- Only the identity-matrix specialization is used in the proof. -/
theorem conclusions_of_coefficients (coef : Coefficients) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  (direct_of_coefficients_only coef).conclusions hd hX S

theorem main_of_howie (howie : Howie) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  conclusions_of_coefficients howie.coefficients hd hX S

end WhiteheadDirect
