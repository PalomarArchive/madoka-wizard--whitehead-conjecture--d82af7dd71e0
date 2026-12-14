import WhiteheadDirect.SideSupport
import WhiteheadDirect.VertexEnds
import WhiteheadDirect.BoundaryIncidence

/-!
# Image and corestriction of a side of a bridge

For an essential polygonal map, every vertex maps to the bouquet point.
A nonempty subcomplex contains a vertex. The edges and faces of its
support are covered at every parameter by a corresponding retained edge
or disk upstairs. Thus the support is exactly the image.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)
  (A : CWComplex.Subcomplex (Set.univ : Set m.src.carrier))

theorem vertex_to_point (ess : m.Essential) (v : EdgeMap.vertex m.src.carrier) :
    m.f (EdgeMap.point (X := m.src.carrier) v).val = P.tgt.marking.pt.val := by
  letI : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  letI := m.sc
  letI : Finite (RelCWComplex.cell m.src.carrier 0) := by
    letI := m.sf
    exact RelCWComplex.FiniteType.finite_cell 0
  have pos : 0 < m.vertices := by
    rw [← m.vc]
    letI : Nonempty (RelCWComplex.cell m.src.carrier 0) := ⟨v⟩
    exact Nat.card_pos
  obtain ⟨a,_⟩ := m.incident ess ⟨0,pos⟩
  obtain ⟨f,b,hf⟩ := EdgeMap.vertex_incident (X := m.src.carrier) m.src.dim
    (P.src.edge a.1) v
  obtain ⟨e,rfl⟩ := P.src.edge.surjective f
  change m.walk P.src.edge (e,b) 0 = _ at hf
  rw [← hf,P.src.reads,P.signed]
  split
  · exact congrArg Subtype.val (P.tgt.marking.b.edge _).source
  · rw [unitInterval.symm_zero]
    exact congrArg Subtype.val (P.tgt.marking.b.edge _).target

theorem side_maps (ess : m.Essential) :
    MapsTo m.f (A : Set m.src.carrier) (P.tgt.marking.selected (P.sideF A) (P.sideL A)) := by
  intro x hx
  obtain ⟨⟨n,i⟩,hi⟩ := Stage.exists_part x
  have ho : x ∈ RelCWComplex.openCell (C := (univ : Set m.src.carrier)) n i := by
    rw [Stage.internal_openCell]
    exact hi
  have mem : i ∈ A.I n := Classical.byContradiction fun hn =>
    (A.disjoint_openCell_subcomplex_of_not_mem hn).notMem_of_mem_left ho hx
  match n with
  | 0 =>
    obtain ⟨z,_,rfl⟩ := ho
    rw [Subsingleton.elim z 0]
    exact .inl (.inl (P.vertex_to_point ess i))
  | 1 =>
    obtain ⟨e,rfl⟩ := P.src.edge.surjective i
    exact (P.edge_preimage_iff _ _ (P.side_support A) (e,true) ho).mpr
      (P.side_letter A _ mem)
  | 2 =>
    obtain ⟨⟨j,k⟩,rfl⟩ := P.face.surjective i
    exact (P.face_preimage_iff _ _ (P.side_support A) ⟨j,k⟩ ho).mpr
      ((P.sideF_iff A j).mpr ⟨k,mem⟩)
  | k+3 => exact ((m.src.dim (k+3) (by omega)).false i).elim

theorem side_covers_edge (l : P.sideL A) (t : I) :
    (P.tgt.marking.b.edge l.val t).val ∈ m.f '' (A : Set m.src.carrier) := by
  obtain ⟨e,he,eq⟩ := (P.sideL_mem A l.val).mp l.property
  let i := m.X.label (e,true)
  let s := if (m.X.direction i).2 then t else unitInterval.symm t
  refine ⟨m.walk P.src.edge (e,true) s,
    A.closedCell_subset_of_mem he (m.walk_mem_closedCell P.src.edge (e,true) s),?_⟩
  rw [P.src.reads,P.signed,eq]
  cases hb : (m.X.direction (m.X.label (e,true))).2 <;> simp [s,i,hb]

theorem side_covers_face (j : P.sideF A) (z : Disk 2) :
    P.tgt.disks.chart j.val z ∈ m.f '' (A : Set m.src.carrier) := by
  obtain ⟨k,hk⟩ := (P.sideF_iff A j.val).mp j.property
  exact ⟨_,P.side_disk A j.val k hk z,P.maps ⟨j.val,k⟩ z⟩

theorem side_image_of_nonempty (ess : m.Essential) (ne : Nonempty A) :
    m.f '' (A : Set m.src.carrier) = P.tgt.marking.selected (P.sideF A) (P.sideL A) := by
  apply Subset.antisymm (P.side_maps A ess).image_subset
  rintro y ((rfl|⟨l,t,rfl⟩)|⟨j,z,rfl⟩)
  · obtain ⟨x⟩ := ne
    obtain ⟨v,hv⟩ := ComponentCW.vertex_in_component A x.property
    exact ⟨_,hv.source_mem,P.vertex_to_point ess v⟩
  · exact P.side_covers_edge A l t
  · exact P.side_covers_face A j z

theorem side_image (ess : m.Essential) (ca : ConnectedSpace A) :
    m.f '' (A : Set m.src.carrier) = P.tgt.marking.selected (P.sideF A) (P.sideL A) :=
  P.side_image_of_nonempty A ess (by infer_instance)

def sideMap (ess : m.Essential) : C(A,P.tgt.marking.selected (P.sideF A) (P.sideL A)) :=
  ⟨fun x => ⟨m.f x.val,P.side_maps A ess x.property⟩,
    (m.f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem side_surjective (ess : m.Essential) (ca : ConnectedSpace A) :
    Function.Surjective (P.sideMap A ess) := by
  intro y
  obtain ⟨x,hx,he⟩ := (show y.val ∈ m.f '' (A : Set m.src.carrier) by
    rw [P.side_image A ess ca]
    exact y.property)
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem side_square (ess : m.Essential) :
    (incl (P.tgt.marking.selected (P.sideF A) (P.sideL A))).comp (P.sideMap A ess) =
      m.f.comp (incl (A : Set m.src.carrier)) := rfl

end WhiteheadDirect.Model.Polygon
