import WhiteheadDirect.TargetData
import WhiteheadDirect.SourceData

/-!
# Polygonal markings of a numbered model

The source disks are individually indexed over their target disks. The
map agrees on each pair of characteristic squares. The lower sides read
oriented source edges on equal subintervals, and the other three sides
are constant. The list records factors in the fundamental group, whose
multiplication reads concatenated paths in reverse order.
-/

open Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

/-- The characteristic map into the carrier of the source. -/
def faceAt (m : Model.{u}) (j : RelCWComplex.cell m.src.carrier 2) (z : Disk 2) :
    m.src.carrier :=
  letI := m.src.internal
  RelCWComplex.map (C := (Set.univ : Set m.src.carrier)) 2 j z.val

/-- A common realization of the target words and their lifted boundary walks. -/
structure Polygon (m : Model.{u}) where
  src : SourceData m
  tgt : TargetData m
  face : (Σ j : Fin m.faces, Fin (m.X.k j)) ≃ RelCWComplex.cell m.src.carrier 2
  signed : ∀ i t, src.label i t = (tgt.marking.b.edge (m.X.letter i)
    (if (m.X.direction i).2 then t else unitInterval.symm t)).val
  maps : ∀ j z, m.f (m.faceAt (face j) z) = tgt.disks.chart j.1 z
  /-- In the displayed list, the successor is the preceding position
  with wraparound. A singleton has itself as successor. -/
  order : ∀ (j : Fin m.faces) (p : Fin m.positions) (u v : List (Fin m.positions)),
    tgt.positions j = u ++ p :: v → m.W.next p = (v ++ u).getLast?.getD p
  bottom : ∀ (j : Fin m.faces) (k : Fin (m.X.k j)) (p : Fin m.positions)
    (u v : List (Fin m.positions)), tgt.positions j = u ++ p :: v → ∀ t s : I,
    (s : ℝ) * ((tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    m.faceAt (face ⟨j,k⟩) (Rose.square s 0) = m.walk src.edge (m.disks.endAt p k.val) t
  sides : ∀ j u v, u = 0 ∨ u = 1 ∨ v = 1 →
    m.faceAt (face j) (Rose.square u v) = m.faceAt (face j) (Rose.square 0 0)

def Marked (m : Model.{u}) : Prop := Nonempty (Polygon m)

namespace Polygon

/-- Cover a closed interval of integer length by its unit subintervals,
numbered from the end of a nonempty list. This includes both endpoints. -/
theorem divide {α : Type*} (l : List α) (hl : l ≠ []) (x : ℝ) (hx : 0 ≤ x)
    (upper : x ≤ l.length) :
    ∃ (p : α) (u v : List α) (t : I), l = u ++ p :: v ∧ x = (v.length : ℝ) + t := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons p v ih =>
    by_cases h : (v.length : ℝ) ≤ x
    · have h' : x ≤ (v.length : ℝ) + 1 := by
        simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using upper
      refine ⟨p,[],v,⟨x - v.length,sub_nonneg.mpr h,?_⟩,rfl,?_⟩
      · exact sub_le_iff_le_add'.mpr h'
      · exact (add_sub_cancel _ _).symm
    · have hv : v ≠ [] := by
        rintro rfl
        exact h (by simpa using hx)
      obtain ⟨q,u,w,t,he,ht⟩ := ih hv (le_of_not_ge h)
      exact ⟨q,p :: u,w,t,congrArg (List.cons p) he,ht⟩

variable {m : Model.{u}} (P : Polygon m)

theorem on_bottom (j : Fin m.faces) (k : Fin (m.X.k j)) (s : I) :
    ∃ p ∈ P.tgt.positions j, ∃ t : I,
      m.faceAt (P.face ⟨j,k⟩) (Rose.square s 0) = m.walk P.src.edge (m.disks.endAt p k.val) t := by
  have ne : P.tgt.positions j ≠ [] := by
    obtain ⟨p,hp⟩ := m.W.nonempty j
    exact List.ne_nil_of_mem ((P.tgt.owner j p).mpr hp)
  have hn : 0 ≤ ((P.tgt.positions j).length : ℝ) := Nat.cast_nonneg _
  obtain ⟨p,u,v,t,he,ht⟩ := divide _ ne _ (mul_nonneg s.property.1 hn)
    (mul_le_of_le_one_left hn s.property.2)
  exact ⟨p,by simp [he],t,P.bottom j k p u v he t s ht⟩

end Polygon
end WhiteheadDirect.Model
