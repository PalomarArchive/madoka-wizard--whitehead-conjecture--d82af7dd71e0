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

variable {mark : Model.{u} → Prop}

/-- The main assertion, using the rationalized abelianization as the
degree-one invariant. The target need not be finite or connected. -/
theorem nullhomotopic (howie : Howie) (rules : PolygonalRules mark)
    {A B : Stage.{u}} (hB : IsSubcomplexOfContractible B)
    (hf : CWComplex.Finite A.carrier) (hc : ConnectedSpace A.carrier)
    (x : A.carrier) (h₁ : Subsingleton (RationalAbelianization (FundamentalGroup A.carrier x)))
    (f : C(A.carrier,B.carrier)) : f.Nullhomotopic :=
  direct howie rules B hB A hf hc x (no_epi_of_rational h₁) f

/-- The same assertion with unbundled ambient, source and subcomplex. -/
theorem nullhomotopic_subcomplex (howie : Howie) (rules : PolygonalRules mark)
    {X E : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)] [ContractibleSpace E]
    (hd : DimLETwo (Set.univ : Set E)) (S : CWComplex.Subcomplex (Set.univ : Set E))
    (dx : DimLETwo (Set.univ : Set X)) [CWComplex.Finite (Set.univ : Set X)]
    [ConnectedSpace X] (x : X)
    (h₁ : Subsingleton (RationalAbelianization (FundamentalGroup X x)))
    (f : C(X,(S : Set E))) : f.Nullhomotopic :=
  ((direct howie rules).subcomplex hd S).univ dx x (no_epi_of_rational h₁) f

/-- The Whitehead implication for a general aspherical ambient complex. -/
theorem aspherical (howie : Howie) (rules : PolygonalRules mark)
    {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) : Aspherical (S : Set X) :=
  (direct howie rules).aspherical_subcomplex hd hX S

/-- In particular, with the actual cubical second homotopy group of mathlib. -/
theorem piTwo (howie : Howie) (rules : PolygonalRules mark)
    {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) (x : (S : Set X)) :
    Subsingleton (π_ 2 (S : Set X) x) :=
  aspherical howie rules hd hX S x 0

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

/-- Both conclusions via direct minimization with the two exposed inputs. -/
theorem main (howie : Howie) (rules : PolygonalRules mark) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  (direct howie rules).conclusions hd hX S

/-- The version using the actual quotient and subpresentation constructions. -/
theorem GeometricData.conclusions (d : GeometricData mark) (coef : Coefficients) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  (d.direct coef).conclusions hd hX S

/-- The version with the fixed polygonal marking, cellular fold and
shortened quotient maps. The remaining assumptions are explicit. -/
theorem PolygonalConstruction.conclusions (d : PolygonalConstruction.{u})
    (coef : Coefficients) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  (d.direct coef).conclusions hd hX S

/-- Relative simplicial replacement is sufficient. No polygonal move
or compatibility with an ambient presentation is an input here. -/
theorem SimplicialReplacement.conclusions (h : SimplicialReplacement.{u})
    (coef : Coefficients) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  (h.direct coef).conclusions hd hX S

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
