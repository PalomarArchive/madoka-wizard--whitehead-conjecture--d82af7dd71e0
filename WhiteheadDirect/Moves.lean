import WhiteheadDirect.Model

/-!
# Passing to a simpler counterexample

A parallel edge projects by a homotopy equivalence. In a collapse we
instead collapse components above a contractible subcomplex.
-/
open Topology CyclicTowers.Topology
open scoped unitInterval
namespace WhiteheadDirect
universe u

/-- A homotopy retract inherits absence of an infinite cyclic quotient.
The lift descends along a homotopy section using covering homotopy. -/
theorem retract_no_cyclic {A B : Stage.{u}} (q : C(A.carrier,B.carrier))
    (s : C(B.carrier,A.carrier)) (right : (q.comp s).Homotopic (ContinuousMap.id _))
    (hc : ConnectedSpace A.carrier) (hc' : ConnectedSpace B.carrier) (x : A.carrier)
    (none : ¬ MapsOntoZ (FundamentalGroup A.carrier x)) :
    ¬ MapsOntoZ (FundamentalGroup B.carrier (q x)) := by
  letI : LocallyPathConnectedSpace A.carrier := A.localPathConnected
  letI : PathConnectedSpace A.carrier := .of_locallyPathConnectedSpace
  rintro ⟨χ,hχ⟩
  obtain ⟨E,t,p,hp,e,he,hker⟩ := topologicalCovers B (q x) χ hχ
  have hr : (FundamentalGroup.map q x).range ≤ (FundamentalGroup.mapOfEq p he).range := by
    rw [← hker]
    rintro _ ⟨w,rfl⟩
    exact character_trivial none (χ.comp (FundamentalGroup.map q x)) w
  obtain ⟨g,⟨-,hg⟩,-⟩ := hp.1.existsUnique_continuousMap_lifts_of_range_le (f := q) he hr
  obtain ⟨H⟩ := right
  have h0 : ∀ b, H (0,b) = p ((g.comp s) b) :=
    fun b => (H.apply_zero b).trans (congrFun hg (s b)).symm
  let K := hp.1.liftHomotopy H (g.comp s) h0
  let j : C(B.carrier,E) := ⟨fun b => K (1,b),K.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  have lifts : p ∘ K = (H : C(I × B.carrier,B.carrier)) :=
    hp.1.liftHomotopy_lifts H.toContinuousMap (g.comp s) h0
  exact hp.no_section j fun b => (congrFun lifts (1,b)).trans (H.apply_one b)

namespace Model

/-- Projection after an elementary homotopy equivalence of the source.
The target can also be restricted, so no inverse is requested there. -/
def Projects (m n : Model.{u}) : Prop :=
  ∃ (e : ContinuousMap.HomotopyEquiv n.src.carrier m.src.carrier)
    (r : C(n.tgt.carrier,m.tgt.carrier)), (m.f.comp e.toFun).Homotopic (r.comp n.f)

theorem Projects.pass {m n : Model.{u}} (h : Projects m n)
    (z : m.NoZ) (ess : m.Essential) : n.NoZ ∧ n.Essential := by
  obtain ⟨e,r,comm⟩ := h
  obtain ⟨x,hx⟩ := z
  exact ⟨⟨_,retract_no_cyclic (A:=m.src) (B:=n.src) e.invFun e.toFun e.left_inv
    m.sc n.sc x hx⟩,essential_of_projection e r comm ess⟩

end Model
end WhiteheadDirect
