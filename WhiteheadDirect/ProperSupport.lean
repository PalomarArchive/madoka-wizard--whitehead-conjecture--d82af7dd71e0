import WhiteheadDirect.CollapseCharts

/-!
# A contractible support cannot remove every face

When all faces are selected, the supporting letters include the label
of every used edge. The complement of the preimage therefore consists
only of vertices. It is finite and closed. Since the preimage is also
closed and contains a point above the target vertex, connectedness forces
the map to factor through the support.
-/

open Set Topology CyclicTowers.Topology
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (h : Supported m.X F L)

include h

theorem preimage_full (used : ∀ e, m.disks.Uses e) (all : ∀ j, j ∈ F) :
    m.f ⁻¹' P.tgt.marking.selected F L = univ := by
  letI := m.src.internal
  letI := m.sf
  letI := m.sc
  letI : Finite (RelCWComplex.cell m.src.carrier 0) := RelCWComplex.FiniteType.finite_cell 0
  let point (i : RelCWComplex.cell m.src.carrier 0) : m.src.carrier :=
    RelCWComplex.map (C := (univ : Set m.src.carrier)) 0 i 0
  let D := m.f ⁻¹' P.tgt.marking.selected F L
  have within : Dᶜ ⊆ Set.range point := by
    intro x hx
    obtain ⟨⟨n,i⟩,hi⟩ := Stage.exists_part x
    have ho : x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) n i := by
      rw [Stage.internal_openCell]
      exact hi
    match n with
    | 0 =>
      obtain ⟨z,_,he⟩ := ho
      exact ⟨i,(congrArg (fun w => RelCWComplex.map (C := (univ : Set m.src.carrier))
        0 i w) (Subsingleton.elim 0 z)).trans he⟩
    | 1 =>
      obtain ⟨e,rfl⟩ := P.src.edge.surjective i
      obtain ⟨p,t,ht,rfl⟩ := used e
      exfalso
      apply hx
      apply (P.edge_preimage_iff F L h (m.disks.endAt p t) ho).mpr
      rw [m.disks.labels p t ht]
      exact h (m.X.owner p) (all _) _ p ((m.W.occurs _ p).mpr rfl) rfl
    | 2 =>
      obtain ⟨j,rfl⟩ := P.face.surjective i
      exact (hx ((P.face_preimage_iff F L h j ho).mpr (all _))).elim
    | k+3 => exact ((m.src.dim (k+3) (by omega)).false i).elim
  have hc : IsClosed Dᶜ := ((Set.finite_range point).subset within).isClosed
  have both : IsClopen D :=
    ⟨(P.tgt.closed F L h).preimage m.f.continuous,by simpa using hc.isOpen_compl⟩
  obtain ⟨x,hx⟩ := m.onto P.tgt.marking.pt.val
  exact both.eq_univ ⟨x,Or.inl (Or.inl hx)⟩

theorem properSupport (ess : m.Essential) (used : ∀ e, m.disks.Uses e)
    (ctr : ContractibleSpace (P.tgt.marking.selected F L)) : ∃ j, j ∉ F := by
  by_contra hn
  have all : ∀ j, j ∈ F := fun j => Classical.byContradiction fun hj => hn ⟨j,hj⟩
  have into (x : m.src.carrier) : m.f x ∈ P.tgt.marking.selected F L := by
    change x ∈ m.f ⁻¹' P.tgt.marking.selected F L
    rw [P.preimage_full F L h used all]
    exact mem_univ _
  let f : C(m.src.carrier,P.tgt.marking.selected F L) :=
    ⟨fun x => ⟨m.f x,into x⟩,m.f.continuous.subtype_mk into⟩
  have contract := (contractible_iff_id_nullhomotopic _).mp ctr
  exact ess ((contract.comp_left f).comp_right (incl _))

end WhiteheadDirect.Model.Polygon
