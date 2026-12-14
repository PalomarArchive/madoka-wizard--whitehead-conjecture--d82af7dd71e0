import WhiteheadDirect.Relabel
import WhiteheadDirect.GraphIndexSpace

/-!
# Numbering the original graph by the vertices of the given diagram

Each diagram vertex is the start of an oriented edge. Its point
determines the index of the actual CW vertex. As every actual vertex
also occurs in this way, the change of numbering is a permutation.
-/

open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (ess : m.Essential)

include ess in
private theorem vertexPermutation :
    ∃ k : Fin m.vertices ≃ Fin m.vertices,
      ∀ a, k (m.X.vertex a) = (Relabel.graph P).vertex a := by
  let G := Relabel.graph P
  let choose := Function.surjInv (m.incident ess)
  let f (v : Fin m.vertices) := G.vertex (choose v)
  have he (a) : f (m.X.vertex a) = G.vertex a := by
    have hc : m.X.vertex (choose (m.X.vertex a)) = m.X.vertex a :=
      Function.rightInverse_surjInv (m.incident ess) _
    apply G.point_injective
    unfold f
    rw [← G.starts,← G.starts]
    exact (P.src.starts _).trans ((congrArg P.src.vertex hc).trans (P.src.starts a).symm)
  obtain ⟨v⟩ := m.has_vertex
  have onto : Function.Surjective f := by
    intro w
    obtain ⟨a,rfl⟩ := G.onto m.sf m.sc (choose v).1 w
    exact ⟨_,he a⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩,he⟩

/-- Keep the actual graph space and all its parametrized edges. -/
def originalGraph (ess : m.Essential) :
    GraphSpace.{u} (Fin m.vertices) (Fin m.edges) m.X.vertex := by
  let G := (Relabel.graph P).toSpace m.sf
  let k := (P.vertexPermutation ess).choose
  have hk (a) : k (m.X.vertex a) = (Relabel.graph P).vertex a :=
    (P.vertexPermutation ess).choose_spec a
  refine {
    space := G.space
    point v := G.point (k v)
    path := G.path
    zero e := (G.zero e).trans (congrArg G.point (hk (e,true)).symm)
    one e := (G.one e).trans (congrArg G.point (hk (e,false)).symm)
    pinj := G.pinj.comp k.injective
    away e t i := G.away e t (k i)
    disj := G.disj
    cover := ?_ }
  intro x
  rcases G.cover x with ⟨v,hv⟩|he
  · obtain ⟨i,rfl⟩ := k.surjective v
    exact .inl ⟨i,hv⟩
  · exact .inr he

theorem originalGraph_point (i : Fin m.vertices) :
    ((P.originalGraph ess).point i).val = P.src.vertex i := by
  obtain ⟨⟨e,b⟩,rfl⟩ := m.incident ess i
  cases b
  · refine (congrArg Subtype.val ((P.originalGraph ess).one e).symm).trans ?_
    have h := (CancelMap.walk_old P (e,false) 0).trans (P.src.starts (e,false))
    simp only [CancelMap.walkPoint,Bool.false_eq_true,if_false,unitInterval.symm_zero] at h
    exact h
  · exact (congrArg Subtype.val ((P.originalGraph ess).zero e).symm).trans
      (P.src.starts (e,true))

include ess in
theorem allEdges (x : EdgeMap.graph m.src.carrier) :
    ∃ e t, EdgeMap.path (X := m.src.carrier) (P.src.edge e) t = x := by
  let G := P.originalGraph ess
  rcases G.cover x with ⟨v,hv⟩|he
  · obtain ⟨⟨e,b⟩,rfl⟩ := m.incident ess v
    cases b
    · exact ⟨e,1,(G.one e).trans hv⟩
    · exact ⟨e,0,(G.zero e).trans hv⟩
  · exact he

end WhiteheadDirect.Model.Polygon
