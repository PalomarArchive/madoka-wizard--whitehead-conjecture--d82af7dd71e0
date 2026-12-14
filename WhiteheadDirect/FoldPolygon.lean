import WhiteheadDirect.FoldModel

/-!
# Transport of the markings through an elementary fold

Every point of a surviving open edge has an edge-interior preimage.
Every such preimage projects along the oriented edge specified by the
quotient of ends. This proves incidence for the newly built model.
-/
open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

attribute [local instance] Stage.internal

namespace FoldPlan
variable {m : Model.{u}} [CompactSpace m.src.carrier] {S : SourceData m} {a b : m.End}
    (P : FoldPlan S a b)

theorem used_image (j : Fin m.edges) (x : m.src.carrier)
    (hx : x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 1 (S.edge j)) :
    P.retained.project x ∈ RelCWComplex.openCell (C := (univ : Set P.model.src.carrier)) 1
      (P.renumber (P.d.send (j,true)).1) := by
  have hc := RelCWComplex.openCell_subset_closedCell _ _ hx
  rw [← EdgeMap.oriented_range (X := m.src.carrier) (S.edge j) true] at hc
  obtain ⟨t,rfl⟩ := hc
  have hin : ¬ (t = 0 ∨ t = 1) :=
    fun ht => (EdgeMap.oriented_notMem_openCell_iff _ _ t).mpr ht hx
  change P.retained.project (m.walk S.edge (j,true) t) ∈ _
  rw [← P.walk_eq]
  exact Classical.byContradiction fun hn =>
    hin ((EdgeMap.oriented_notMem_openCell_iff (X := P.model.src.carrier)
      (P.renumber (P.d.send (j,true)).1) (P.d.send (j,true)).2 t).mp hn)

theorem lift_edge (x : m.src.carrier) (i : Fin P.e)
    (ho : P.retained.project x ∈ RelCWComplex.openCell (C := (univ : Set P.model.src.carrier))
      1 (P.renumber i)) :
    ∃ k, x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 1 (S.edge k) := by
  obtain ⟨y,hy,eq⟩ := (Set.ext_iff.mp
    (P.retained.open_stage 1 (P.renumber i)) (P.retained.project x)).mp ho
  obtain ⟨⟨n,j⟩,hx⟩ := Stage.exists_part x
  have hj : x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) n j := by
    rw [Stage.internal_openCell]; exact hx
  have hd : n = 1 := EdgeMap.fold_dimension (X := m.src.carrier)
    (e := S.edge a.1) (f := S.edge b.1) (b := a.2) (c := b.2) (x := x) (y := y)
    (n := n) (i := j) (k := 1) (j := (P.renumber i).val)
    P.pair hj hy (P.retained.homeo.injective eq.symm)
  subst n
  exact ⟨S.edge.symm j, by rw [S.edge.apply_symm_apply]; exact hj⟩

private theorem eq_index {Z : Type u} [TopologicalSpace Z] [CWComplex (univ : Set Z)]
    {x : Z} {i j : OldCell Z 1} (hi : x ∈ RelCWComplex.openCell 1 i)
    (hj : x ∈ RelCWComplex.openCell 1 j) : i = j := by
  have hs := RelCWComplex.eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr ⟨x,hi,hj⟩)
  exact eq_of_heq (Sigma.mk.inj hs).2

theorem incidence (J : RelCWComplex.cell m.src.carrier 2) (i : Fin P.e)
    (he : ¬ Disjoint (RelCWComplex.cellFrontier (C := (univ : Set P.model.src.carrier)) 2 J)
      (RelCWComplex.openCell (C := (univ : Set P.model.src.carrier)) 1 (P.renumber i))) :
    P.d.disks.Uses i := by
  obtain ⟨u,hu,ho⟩ := Set.not_disjoint_iff.mp he
  have hu' := (Set.ext_iff.mp (P.retained.frontier_stage 2 J) u).mp hu
  obtain ⟨x,hx,eq⟩ := hu'
  have hu : P.retained.project x ∈ RelCWComplex.openCell
      (C := (univ : Set P.model.src.carrier)) 1 (P.renumber i) :=
    Set.mem_of_eq_of_mem eq ho
  obtain ⟨k,hk⟩ := P.lift_edge x i hu
  have used := S.incidence J k (Set.not_disjoint_iff.mpr ⟨x,hx,hk⟩)
  have heq : P.renumber (P.d.send (k,true)).1 = P.renumber i :=
    eq_index (Z := P.model.src.carrier) (P.used_image k x hk) hu
  exact (P.renumber.injective heq) ▸ P.d.uses k used

def source : SourceData P.model where
  edge := P.renumber
  vertex i := P.retained.homeo (P.l i).val
  label := S.label
  starts := by
    intro w
    obtain ⟨t,rfl⟩ := P.d.ontoE w
    change P.model.walk P.renumber (P.d.send t) 0 =
      P.retained.homeo (P.l (P.d.vertex (P.d.send t))).val
    rw [P.walk_eq,S.starts,P.d.starts,P.vertices]
    rfl
  reads := by
    intro w t
    obtain ⟨i,rfl⟩ := P.d.ontoE w
    change P.induced (P.model.walk P.renumber (P.d.send i) t) =
      S.label (P.d.label (P.d.send i)) t
    rw [P.walk_eq,P.comm,S.reads,P.d.reads]
  incidence := P.incidence

def target (T : TargetData m) : TargetData P.model where
  positions := T.positions
  owner := T.owner
  unique := T.unique
  disks := T.disks
  marking := T.marking
  trace := T.trace
  ambient := T.ambient

end FoldPlan

namespace Polygon
variable {m : Model.{u}} (R : Polygon m)

section Plan
variable [CompactSpace m.src.carrier] {a b : m.End} (P : FoldPlan R.src a b)

/-- All pointwise equalities of the polygon survive, including both
endpoints of each interval and the three constant sides of a square. -/
def folded : Polygon P.model where
  src := P.source
  tgt := P.target R.tgt
  face := R.face
  signed := R.signed
  maps j z := (congrArg P.induced (P.face_eq (R.face j) z)).trans
    ((P.comm _).trans (R.maps j z))
  order := R.order
  bottom j k p u v word t s time :=
    (P.face_eq (R.face ⟨j,k⟩) _).trans
      ((congrArg P.retained.project (R.bottom j k p u v word t s time)).trans
        (P.walk_eq _ _).symm)
  sides j u v side :=
    (P.face_eq (R.face j) _).trans
      ((congrArg P.retained.project (R.sides j u v side)).trans
        (P.face_eq (R.face j) _).symm)
end Plan

include R in
theorem fold (ess : m.Essential) (a b : m.End) (v : m.X.vertex a = m.X.vertex b)
    (lab : m.X.label a = m.X.label b) (ne : a ≠ b) :
    ∃ n : Model.{u}, Marked n ∧ n.height = m.height ∧ n.complexity = m.complexity ∧
      n.edges < m.edges ∧ R.src.AfterFold n v lab ne := by
  letI := m.sf
  letI : CompactSpace m.src.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact m.src.carrier)
  obtain ⟨P⟩ := FoldPlan.exists_plan R.src ess v lab ne
  exact ⟨P.model,⟨R.folded P⟩,rfl,rfl,P.fewer,P.afterFold v lab ne⟩

end Polygon
end WhiteheadDirect.Model
