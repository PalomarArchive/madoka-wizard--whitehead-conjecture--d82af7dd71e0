import WhiteheadDirect.CancelReading
import WhiteheadDirect.FoldNumber
import WhiteheadDirect.ShortDisks

/-!
# Shrinking a backtrack on every lifted walk

Both intervals are clipped at the same moving point on the edge.
Only their shared endpoint moves. The join holds also when this
endpoint is the basepoint of the parametrized loop.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)

def cycle : WordCycle P.tgt.positions m.X.owner :=
  ⟨m.W.next,P.tgt.owner,m.W.nonempty,m.W.same,m.W.cyclic,P.order⟩

structure Turn (m : Model.{u}) where
  p : Fin m.positions
  inv : m.W.start (m.W.next p) = m.X.opp (m.W.start p)
  lift : ∀ t, t < m.X.k (m.X.owner p) →
    m.disks.endAt (m.W.next p) t = reverseEnd (m.disks.endAt p t)

namespace Turn

variable (T : Turn m)

theorem ne : m.W.next T.p ≠ T.p := m.inverse_next_ne T.p T.inv

def clip (a : Fin m.positions) : C(I × I,I) :=
  if a = T.p then
    ⟨fun x => min x.2 (unitInterval.symm x.1),
     continuous_snd.min (unitInterval.continuous_symm.comp continuous_fst)⟩
  else if a = m.W.next T.p then
    ⟨fun x => max x.2 x.1,continuous_snd.max continuous_fst⟩
  else ⟨Prod.snd,continuous_snd⟩

theorem clip_zero (a : Fin m.positions) (r : I) : T.clip a (0,r) = r := by
  unfold clip
  split_ifs <;> simp
  exact r.2.2

theorem clip_keep (a : Fin m.positions) (h : m.erasePair T.p a = true) (t r : I) :
    T.clip a (t,r) = r := by
  simp [erasePair] at h
  simp [clip,h.1,h.2]

theorem clip_erase (a : Fin m.positions) (h : m.erasePair T.p a = false) (r s : I) :
    T.clip a (1,r) = T.clip a (1,s) := by
  simp [erasePair] at h
  rcases eq_or_ne a T.p with rfl | ne
  · simp [clip]
  · rw [h ne]
    simp [clip,T.ne,max_eq_right (show r ≤ 1 from r.2.2),max_eq_right (show s ≤ 1 from s.2.2)]

def strip (a : Fin m.positions) (k : ℕ) : C(I × I,m.src.carrier) :=
  (m.walk P.src.edge (m.disks.endAt a k)).comp (T.clip a)

theorem join (a : Fin m.positions) (k : ℕ) (hk : k < m.X.k (m.X.owner a)) (t : I) :
    T.strip P a k (t,1) = T.strip P (m.W.next a) k (t,0) := by
  simp only [strip,ContinuousMap.comp_apply]
  by_cases hp : a = T.p
  · subst a
    rw [T.lift k hk,P.src.walk_reverse]
    simp [clip,T.ne,min_eq_right (show unitInterval.symm t ≤ 1 from (unitInterval.symm t).2.2)]
  · have hn : m.W.next a ≠ m.W.next T.p := fun h => hp (P.cycle.bijective.1 h)
    have h1 : T.clip a (t,1) = 1 := by
      unfold clip
      split_ifs <;> simp_all only [ContinuousMap.coe_mk,max_eq_left (show t ≤ 1 from t.2.2)]
    have h0 : T.clip (m.W.next a) (t,0) = 0 := by
      unfold clip
      split_ifs <;> simp_all only [ContinuousMap.coe_mk,min_eq_left
        (show 0 ≤ unitInterval.symm t from (unitInterval.symm t).2.1)]
    rw [h1,h0,← unitInterval.symm_zero,← P.src.walk_reverse,P.src.starts,P.src.starts,
      m.disks.joins a k hk]

end Turn
end WhiteheadDirect.Model.Polygon
