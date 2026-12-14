import WhiteheadDirect.ReplaceCW

/-!
# Polygonal normalization and all six moves for arbitrary CW pairs

Compactness of the source suffices even for an infinite target.
The coefficient theorem enters only in the minimality argument.
-/
open Topology CyclicTowers.Topology
namespace WhiteheadDirect
universe u

theorem initial_normalization {A B : Stage.{u}} (hb : IsSubcomplexOfContractible B)
    (fa : CWComplex.Finite A.carrier) (ca : ConnectedSpace A.carrier)
    (f : C(A.carrier,B.carrier)) :
    ∃ m : Model.{u}, m.Marked ∧ m.NormalForm A B f :=
  (simplicialTargetOfSubcomplexOfContractible B hb).normalize (A := A) fa ca f

theorem polygonalConstruction : PolygonalConstruction.{u} :=
  simplicialReplacement.construction

theorem polygonalRules : PolygonalRules Model.Marked.{u} :=
  polygonalConstruction.rules

theorem direct_of_coefficients_only (coef : Coefficients) : DirectTheorem.{u} := by
  intro B hB A hf hc a hz f
  exact null_of_normalization (A := A) (B := B) coef
    (fun g _ => initial_normalization (A := A) (B := B) hB hf hc g) a hz f

theorem direct_of_howie (howie : Howie) : DirectTheorem.{u} :=
  direct_of_coefficients_only howie.coefficients

end WhiteheadDirect
