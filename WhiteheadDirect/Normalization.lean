import WhiteheadDirect.Moves

/-!
# Projections in the initial normalization

The continuous map on the source can be built in stages. A retraction
up to homotopy, a fold with the common path condition, and a map inducing
surjections of fundamental groups each preserve absence of a cyclic
quotient. The argument follows the image of the chosen basepoint.
-/

open Topology CyclicTowers.Topology
namespace WhiteheadDirect
universe u

inductive SourceProjection : ∀ {A B : Stage.{u}}, C(A.carrier,B.carrier) → Prop
  | retract {A B : Stage.{u}} (q : C(A.carrier,B.carrier)) (s : C(B.carrier,A.carrier))
      (right : (q.comp s).Homotopic (ContinuousMap.id _))
      (hc : ConnectedSpace A.carrier) (hc' : ConnectedSpace B.carrier) :
      SourceProjection (A := A) (B := B) q
  | quotient {A B : Stage.{u}} (q : C(A.carrier,B.carrier))
      (hf : CWComplex.Finite A.carrier) (hc : ConnectedSpace A.carrier)
      (onto : Function.Surjective q) (paths : FoldPaths q) :
      SourceProjection (A := A) (B := B) q
  | epi {A B : Stage.{u}} (p : C(A.carrier,B.carrier))
      (sur : ∀ x, Function.Surjective (FundamentalGroup.map p x)) :
      SourceProjection (A := A) (B := B) p
  | comp {A M B : Stage.{u}} {p : C(A.carrier,M.carrier)} {q : C(M.carrier,B.carrier)}
      (hp : SourceProjection (A := A) (B := M) p)
      (hq : SourceProjection (A := M) (B := B) q) :
      SourceProjection (A := A) (B := B) (q.comp p)

theorem SourceProjection.pass {A B : Stage.{u}} {p : C(A.carrier,B.carrier)}
    (h : SourceProjection (A := A) (B := B) p) (x : A.carrier)
    (hx : ¬ MapsOntoZ (FundamentalGroup A.carrier x)) :
    ¬ MapsOntoZ (FundamentalGroup B.carrier (p x)) := by
  induction h with
  | @retract A B q s right hc hc' =>
    exact retract_no_cyclic (A := A) (B := B) q s right hc hc' x hx
  | @quotient A B q hf hc onto paths =>
    exact fold_no_cyclic (A := A) (B := B) q hf hc onto paths x hx
  | epi p sur =>
    rintro ⟨χ,hχ⟩
    exact hx ⟨χ.comp (FundamentalGroup.map p x),hχ.comp (sur x)⟩
  | comp hp hq ihp ihq =>
    exact ihq _ (ihp x hx)

namespace Model

/-- Only the composite diagram is required to commute up to homotopy. -/
def NormalForm (m : Model.{u}) (A B : Stage.{u}) (f : C(A.carrier,B.carrier)) : Prop :=
  ∃ (p : C(A.carrier,m.src.carrier)) (r : C(m.tgt.carrier,B.carrier)),
    SourceProjection (A := A) (B := m.src) p ∧ f.Homotopic (r.comp (m.f.comp p))

theorem NormalForm.pass {m : Model.{u}} {A B : Stage.{u}} {f : C(A.carrier,B.carrier)}
    (h : m.NormalForm A B f) (x : A.carrier)
    (hx : ¬ MapsOntoZ (FundamentalGroup A.carrier x)) (hf : ¬ f.Nullhomotopic) :
    m.NoZ ∧ m.Essential := by
  obtain ⟨p,r,hp,comm⟩ := h
  exact ⟨⟨p x,hp.pass x hx⟩,essential_of_factor p r comm hf⟩

theorem Represents.normalForm {m : Model.{u}} {A B : Stage.{u}} {f : C(A.carrier,B.carrier)}
    (h : m.Represents A B f) : m.NormalForm A B f := by
  obtain ⟨p,r,sur,comm⟩ := h
  exact ⟨p,r,.epi p sur,comm⟩

end Model
end WhiteheadDirect
