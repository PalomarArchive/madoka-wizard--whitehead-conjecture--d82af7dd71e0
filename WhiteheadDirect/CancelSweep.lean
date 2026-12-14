import WhiteheadDirect.CancelTurn
import WhiteheadDirect.GlueIntervals

/-!
# Simultaneous deformation of the lifted boundary loops
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)

variable (T : Turn m) (j : Fin m.faces)

theorem nonempty_word : P.tgt.positions j ≠ [] := by
  obtain ⟨a,h⟩ := m.W.nonempty j
  exact List.ne_nil_of_mem ((P.tgt.owner j a).mpr h)

structure Sweep where
  H : Fin (m.X.k j) → C(I × I,m.src.carrier)
  val : ∀ k a u v, P.tgt.positions j = u ++ a :: v → ∀ t s r : I,
    (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (r : ℝ) →
    H k (t,s) = T.strip P a k.val (t,r)

theorem sweep : Nonempty (P.Sweep T j) := by
  have join (k : Fin (m.X.k j)) (u : List (Fin m.positions)) (a b : Fin m.positions)
      (v : List (Fin m.positions)) (word : P.tgt.positions j = u ++ b :: a :: v) (t : I) :
      T.strip P a k.val (t,1) = T.strip P b k.val (t,0) := by
    have eq := P.order j a (u ++ [b]) v (by rw [word,List.append_assoc]; rfl)
    rw [← List.append_assoc,List.getLast?_concat] at eq
    have own := (P.tgt.owner j a).mp (by simp [word])
    rw [← show m.W.next a = b from eq]
    exact T.join P a k.val (by rw [own]; exact k.isLt) t
  choose h v' using fun (k : Fin (m.X.k j)) => glueIntervals _ (P.nonempty_word j) (fun a => T.strip P a k.val) (join k)
  exact ⟨⟨h,fun k a u v => v' k u a v⟩⟩

namespace Sweep
variable {P T j} (D : P.Sweep T j)

theorem closed (k : Fin (m.X.k j)) (t : I) : D.H k (t,1) = D.H k (t,0) := by
  obtain ⟨a,v,w⟩ := List.exists_cons_of_ne_nil (P.nonempty_word j)
  obtain ⟨x,hx⟩ := (P.cycle.adjacent j a [] v w).resolve_left (by simp) |>.2
  have own := (P.tgt.owner j a).mp (by simp [w])
  rw [D.val k a [] v w t 1 1 (by simp [w]),
    D.val k _ x [] (w.trans hx) t 0 0 (by simp)]
  exact T.join P a k.val (by rw [own]; exact k.isLt) t

theorem portion (s : I) : ∃ a u v, ∃ r : I, P.tgt.positions j = u ++ a :: v ∧
    (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (r : ℝ) :=
  divide _ (P.nonempty_word j) _ (mul_nonneg s.2.1 (Nat.cast_nonneg _))
    (mul_le_of_le_one_left (Nat.cast_nonneg _) s.2.2)

theorem initial (k : Fin (m.X.k j)) (s : I) :
    D.H k (0,s) = m.faceAt (P.face ⟨j,k⟩) (Rose.square s 0) := by
  obtain ⟨a,u,v,r,w,hr⟩ := portion (P := P) (j := j) s
  rw [D.val k a u v w 0 s r hr,P.bottom j k a u v w r s hr]
  simp only [Turn.strip,ContinuousMap.comp_apply,T.clip_zero]

theorem natural (k l : Fin (m.X.k j)) (t s : I) :
    m.f (D.H k (t,s)) = m.f (D.H l (t,s)) := by
  obtain ⟨a,u,v,r,w,hr⟩ := portion (P := P) (j := j) s
  have own := (P.tgt.owner j a).mp (by simp [w])
  rw [D.val k a u v w t s r hr,D.val l a u v w t s r hr]
  simp only [Turn.strip,ContinuousMap.comp_apply,P.src.reads,
    m.disks.labels a k.val (by rw [own]; exact k.isLt),
    m.disks.labels a l.val (by rw [own]; exact l.isLt)]

theorem graph (k : Fin (m.X.k j)) (t s : I) : D.H k (t,s) ∈ EdgeMap.graph m.src.carrier := by
  obtain ⟨a,u,v,r,w,hr⟩ := portion (P := P) (j := j) s
  rw [D.val k a u v w t s r hr]
  simp only [Turn.strip,ContinuousMap.comp_apply]
  generalize m.disks.endAt a k.val = e
  rcases e with ⟨i,_|_⟩
  · exact (EdgeMap.path (X := m.src.carrier) (P.src.edge i) (unitInterval.symm (T.clip a (t,r)))).property
  · exact (EdgeMap.path (X := m.src.carrier) (P.src.edge i) (T.clip a (t,r))).property

theorem erased (k : Fin (m.X.k j)) (a : Fin m.positions) (u v : List (Fin m.positions))
    (word : P.tgt.positions j = u ++ a :: v) (gone : m.erasePair T.p a = false)
    (s t : I) (s0 : (v.length : ℝ) ≤ (s : ℝ) * (P.tgt.positions j).length)
    (s1 : (s : ℝ) * (P.tgt.positions j).length ≤ (v.length : ℝ) + 1)
    (t0 : (v.length : ℝ) ≤ (t : ℝ) * (P.tgt.positions j).length)
    (t1 : (t : ℝ) * (P.tgt.positions j).length ≤ (v.length : ℝ) + 1) :
    D.H k (1,s) = D.H k (1,t) := by
  let x : I := ⟨(s : ℝ) * (P.tgt.positions j).length - v.length,
    sub_nonneg.mpr s0,sub_le_iff_le_add'.mpr s1⟩
  let y : I := ⟨(t : ℝ) * (P.tgt.positions j).length - v.length,
    sub_nonneg.mpr t0,sub_le_iff_le_add'.mpr t1⟩
  rw [D.val k a u v word 1 s x (add_sub_cancel _ _).symm,
    D.val k a u v word 1 t y (add_sub_cancel _ _).symm]
  simp only [Turn.strip,ContinuousMap.comp_apply,T.clip_erase a gone x y]

end Sweep
end WhiteheadDirect.Model.Polygon
