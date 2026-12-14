import WhiteheadDirect.PolygonalRules

/-!
# Minimality without an assumption about initial maps

The canonical marking comes with all six moves. Their use in the
minimality argument is independent of how the initial map was obtained.
-/
open Set Topology CyclicTowers.Topology CyclicTowers.Counting
namespace WhiteheadDirect
universe u

theorem no_marked_counterexamples (coef : Coefficients) : Model.bad Model.Marked.{u} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro m hm
  obtain ⟨n,hn,opt⟩ := exists_optimal (Model.bad Model.Marked) ⟨m,hm⟩
    Model.complexity Model.height Model.edges (fun n _ => valid_profile n.X)
  obtain ⟨P⟩ := hn.1
  obtain ⟨loc,t,used⟩ := Model.normalized opt hn.2.1 hn.2.2
    ((P.elementary hn.2.2).moves hn.2.1)
  exact Model.graph_contradiction coef P.tgt.presented hn.2.1 hn.2.2
    opt.minimal loc t (P.graphs hn.2.2 used).moves

theorem Model.Marked.null {m : Model.{u}} (mark : m.Marked) (coef : Coefficients)
    (z : m.NoZ) : m.f.Nullhomotopic := by
  by_contra ess
  have bad : m ∈ Model.bad Model.Marked := ⟨mark,z,ess⟩
  rw [no_marked_counterexamples coef] at bad
  exact bad

theorem null_of_normalization {B A : Stage.{u}}
    (coef : Coefficients)
    (normal : ∀ f : C(A.carrier,B.carrier), ¬ f.Nullhomotopic →
      ∃ m : Model.{u}, m.Marked ∧ m.NormalForm A B f)
    (x : A.carrier) (hx : ¬ MapsOntoZ (FundamentalGroup A.carrier x))
    (f : C(A.carrier,B.carrier)) : f.Nullhomotopic := by
  by_contra ess
  obtain ⟨m,mark,form⟩ := normal f ess
  obtain ⟨z,essential⟩ := form.pass x hx ess
  exact essential (mark.null coef z)

end WhiteheadDirect
