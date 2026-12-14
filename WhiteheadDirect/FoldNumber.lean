import WhiteheadDirect.FoldCells
import WhiteheadDirect.FoldEnds
import WhiteheadDirect.SourceData
import WhiteheadDirect.VertexEnds

/-!
Identify the vertices by their images under the projection of the fold.
Connectedness makes this enumeration exhaustive. The induced map on
oriented edge ends agrees with the geometric projection for all times.
-/
open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

attribute [local instance] Stage.internal

namespace SourceData
variable {m : Model.{u}} (S : SourceData m) {a b : m.End}

theorem walk_reverse (a : m.End) (t : I) :
    m.walk S.edge (reverseEnd a) t = m.walk S.edge a (unitInterval.symm t) :=
  EdgeMap.oriented_symm (X := m.src.carrier) (S.edge a.1) a.2 t

theorem vertex_image (ess : m.Essential) {Y : Type u} [TopologicalSpace Y]
    (q : C(m.src.carrier,Y)) (i : Fin m.vertices) :
    q (S.vertex i) ∈ FoldCells.vertexImage q := by
  obtain ⟨⟨j,b⟩,rfl⟩ := m.incident ess i
  rw [← S.starts]
  cases b
  · exact ⟨EdgeMap.right (X := m.src.carrier) (S.edge j),by
      change q _ = q (EdgeMap.oriented (X := m.src.carrier) (S.edge j) false 0)
      rw [EdgeMap.oriented_false,unitInterval.symm_zero,EdgeMap.path_one]⟩
  · exact ⟨EdgeMap.left (X := m.src.carrier) (S.edge j),by
      change q _ = q (EdgeMap.oriented (X := m.src.carrier) (S.edge j) true 0)
      rw [EdgeMap.oriented_true,EdgeMap.path_zero]⟩

theorem vertices_onto (e : Fin m.edges) {Y : Type u} [TopologicalSpace Y]
    (q : C(m.src.carrier,Y)) (y : FoldCells.vertexImage q) :
    ∃ i, q (S.vertex i) = y.val := by
  letI : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  letI := m.sc
  obtain ⟨y,v,rfl⟩ := y
  obtain ⟨g,b,hg⟩ := EdgeMap.vertex_incident (X := m.src.carrier) m.src.dim (S.edge e) v
  obtain ⟨j,rfl⟩ := S.edge.surjective g
  exact ⟨m.X.vertex (j,b),congrArg q ((S.starts (j,b)).symm.trans hg)⟩

variable [CompactSpace m.src.carrier]
  (h : QuotientMoves.EdgePair (m.walk S.edge a) (m.walk S.edge b))

theorem numbers (ess : m.Essential) (ne : a.1 ≠ b.1)
    (lab : m.X.label a = m.X.label b) (base : m.X.vertex a = m.X.vertex b) :
    ∃ (v e : ℕ) (d : EndFold m a b v e) (l : Fin v ≃ FoldCells.vertexImage h.fold.proj),
      e < m.edges ∧ ∀ i, (l (d.vert i)).val = h.fold.proj (S.vertex i) := by
  let q := h.fold.proj
  letI : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  letI : Finite (FoldCells.vertexImage q) :=
    FoldCells.finite_cells q (S.edge b.1) 0
  let l := (Finite.equivFin (FoldCells.vertexImage q)).symm
  let p := fun i => l.symm ⟨q (S.vertex i), S.vertex_image ess q i⟩
  have hp (i) : (l (p i)).val = q (S.vertex i) :=
    congrArg Subtype.val (l.apply_symm_apply _)
  have onto : Function.Surjective p := by
    intro y
    obtain ⟨i,hi⟩ := S.vertices_onto b.1 q (l y)
    exact ⟨i,l.injective (Subtype.ext ((hp i).trans hi))⟩
  have tips : p (m.X.vertex (reverseEnd a)) = p (m.X.vertex (reverseEnd b)) := by
    apply l.injective
    apply Subtype.ext
    rw [hp,hp,← S.starts,← S.starts,S.walk_reverse,S.walk_reverse]
    exact h.identify _
  obtain ⟨e,d,lt,eq⟩ := EndFold.exists_fold (m := m) p onto ne lab base tips
  exact ⟨_,e,d,l,lt,fun i => by rw [eq]; exact hp i⟩

theorem send_time {v e : ℕ} (d : EndFold m a b v e) (i : m.End) (t : I) :
    h.fold.proj (m.walk S.edge ((d.number (d.send i).1).val,(d.send i).2) t) =
      h.fold.proj (m.walk S.edge i t) := by
  rcases d.image i with eq|⟨eq,h'⟩|⟨eq,h'⟩
  · rw [eq]
  · rw [h',eq]
    exact h.identify _
  · rw [h',eq,S.walk_reverse,S.walk_reverse]
    exact h.identify _

end SourceData
end WhiteheadDirect.Model
