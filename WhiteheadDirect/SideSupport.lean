import WhiteheadDirect.BridgePieces
import WhiteheadDirect.ShortIntervals

/-!
# The support of the image of a subcomplex

Retain the target faces having at least one source disk in the given
subcomplex, and retain every target letter with a lift in the subcomplex.
Every occurrence in each retained copy still traverses an entire edge.
Testing the centre of that edge proves membership of the one-cell.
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

def sideF : Finset (Fin m.faces) :=
  Finset.univ.filter fun j => 0 < P.copies A j

open scoped Classical in
def sideL : Finset (Fin m.letters) :=
  Finset.univ.filter fun l =>
    ∃ e : Fin m.edges, P.src.edge e ∈ A.I 1 ∧ m.X.letter (m.X.label (e,true)) = l

theorem sideF_mem (j : Fin m.faces) : j ∈ P.sideF A ↔ 0 < P.copies A j := by
  simp only [sideF,Finset.mem_filter,Finset.mem_univ,true_and]

theorem sideF_iff (j : Fin m.faces) :
    j ∈ P.sideF A ↔ ∃ k, P.face ⟨j,k⟩ ∈ A.I 2 := by
  classical
  rw [P.sideF_mem,copies,Nat.card_eq_fintype_card,Fintype.card_pos_iff]
  exact ⟨fun ⟨k⟩ => ⟨k.val,k.property⟩,fun ⟨k,hk⟩ => ⟨⟨k,hk⟩⟩⟩

theorem sideL_mem (l : Fin m.letters) :
    l ∈ P.sideL A ↔
      ∃ e : Fin m.edges, P.src.edge e ∈ A.I 1 ∧ m.X.letter (m.X.label (e,true)) = l := by
  simp only [sideL,Finset.mem_filter,Finset.mem_univ,true_and]

theorem side_letter (a : m.End) (ha : P.src.edge a.1 ∈ A.I 1) :
    m.X.letter (m.X.label a) ∈ P.sideL A := by
  refine (P.sideL_mem A _).mpr ⟨a.1,ha,?_⟩
  rcases a with ⟨e,b⟩
  cases b
  · change m.X.letter (m.X.label (e,!false)) = m.X.letter (m.X.label (e,false))
    rw [m.disks.consistent,m.X.letter_opp]
  · rfl

theorem side_disk (j : Fin m.faces) (k : Fin (m.X.k j)) (hk : P.face ⟨j,k⟩ ∈ A.I 2)
    (z : Disk 2) : m.faceAt (P.face ⟨j,k⟩) z ∈ A :=
  A.closedCell_subset_of_mem hk ⟨z.val,z.property,rfl⟩

/-- Each position of an individual retained lift traverses an edge of the side. -/
theorem side_lift (j : Fin m.faces) (k : Fin (m.X.k j)) (hk : P.face ⟨j,k⟩ ∈ A.I 2)
    (p : Fin m.positions) (hp : m.X.owner p = j) :
    P.src.edge (m.disks.endAt p k.val).1 ∈ A.I 1 := by
  let a := m.disks.endAt p k.val
  have ho := RelCWComplex.map_zero_mem_openCell (C := (univ : Set m.src.carrier))
    1 (P.src.edge a.1)
  have hc := RelCWComplex.openCell_subset_closedCell _ _ ho
  rw [← EdgeMap.oriented_range (X := m.src.carrier) _ a.2] at hc
  obtain ⟨t,ht⟩ := hc
  obtain ⟨u,v,word⟩ := List.append_of_mem ((P.tgt.owner j p).mpr hp)
  obtain ⟨s,time⟩ := time_exists _ _ _ _ word t
  have mem := P.side_disk A j k hk (Rose.square s 0)
  rw [P.bottom j k p u v word t s time] at mem
  change m.walk P.src.edge (m.disks.endAt p k.val) t = _ at ht
  rw [ht] at mem
  exact Classical.byContradiction fun hn =>
    (A.disjoint_openCell_subcomplex_of_not_mem hn).notMem_of_mem_left ho mem

theorem side_support : Supported m.X (P.sideF A) (P.sideL A) := by
  intro j hj l p hocc own
  obtain ⟨k,hk⟩ := (P.sideF_iff A j).mp hj
  have mem := P.side_letter A _ (P.side_lift A j k hk p own)
  rwa [m.disks.labels p k.val (by rw [own]; exact k.isLt),(m.W.occurs l p).mp hocc] at mem

end WhiteheadDirect.Model.Polygon
