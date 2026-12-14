module

public import WhiteheadDirect.PivotExpandData
public import WhiteheadDirect.Plan
public import WhiteheadDirect.PureNames
public import WhiteheadDirect.Model

/-!
# Polygon data before collapsing the pivot edges

The expanded lists insert one connecting edge at each crossing.
At an old position the next edge is determined by the last entry
of the successor block, including at the cyclic seam.
-/

@[expose] public section

noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (H : Finset (Fin m.dirs))

def expandOrigin : m.expandPos H → Fin m.positions
  | .inl p => p
  | .inr p => p.val

theorem mem_expandBlock (p : Fin m.positions) (q : m.expandPos H) :
    q ∈ m.expandBlock H p ↔ m.expandOrigin H q = p := by
  rcases q with q|⟨q,hq⟩
  · unfold expandBlock
    split <;> simp [expandOrigin]
  · by_cases he : q = p
    · subst q
      simp [expandBlock,expandOrigin,hq]
    · unfold expandBlock
      split <;> simp [expandOrigin,Subtype.ext_iff,he]

theorem expand_unique (l : List (Fin m.positions)) (nd : l.Nodup) :
    (l.flatMap (m.expandBlock H)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    unfold expandBlock
    split <;> simp
  · refine List.Pairwise.imp ?_ nd
    intro p q hp a ha hb
    exact hp (((m.mem_expandBlock H p a).mp ha).symm.trans ((m.mem_expandBlock H q a).mp hb))

def expandLast (p : Fin m.positions) : m.expandPos H :=
  if h : m.crosses H p then .inr ⟨p,h⟩ else .inl p

private theorem last_blocks (l : List (Fin m.positions)) :
    (l.flatMap (m.expandBlock H)).getLast? = l.getLast?.map (m.expandLast H) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons,List.getLast?_append,ih,List.getLast?_cons]
    cases l.getLast? with
    | some q => rfl
    | none =>
      change (m.expandBlock H p).getLast? = some (m.expandLast H p)
      unfold expandLast expandBlock
      split <;> rfl

namespace Polygon
variable {m : Model.{u}} (P : Polygon m) (H : Finset (Fin m.dirs))

def expandWords (j : Fin m.faces) := (P.tgt.positions j).flatMap (m.expandBlock H)

theorem expand_mem (j : Fin m.faces) (p : m.expandPos H) :
    p ∈ P.expandWords H j ↔ m.expandOwner H p = j := by
  simp only [expandWords,List.mem_flatMap,m.mem_expandBlock,P.tgt.owner]
  have h : m.X.owner (m.expandOrigin H p) = m.expandOwner H p := by cases p <;> rfl
  exact ⟨fun ⟨q,hq,eq⟩ => h.symm.trans ((congrArg m.X.owner eq).trans hq),
    fun he => ⟨_,h.trans he,rfl⟩⟩

def expandCycle : WordCycle (P.expandWords H) (m.expandOwner H) := by
  refine WordCycle.build _ _ (P.expand_mem H) (fun j => m.expand_unique H _ (P.tgt.unique j)) ?_
  intro j
  obtain ⟨p,hp⟩ := m.W.nonempty j
  exact List.ne_nil_of_mem ((P.expand_mem H j (.inl p)).mpr hp)

theorem expand_next_inr (p : m.turnPos H) :
    (P.expandCycle H).next (.inr p) = .inl p.val := by
  let j := m.X.owner p.val
  obtain ⟨u,v,w⟩ := List.append_of_mem ((P.tgt.owner j p.val).mpr rfl)
  have he : P.expandWords H j = (u.flatMap (m.expandBlock H) ++ [.inl p.val]) ++
      .inr p :: v.flatMap (m.expandBlock H) := by
    rw [expandWords,w,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rw [expandBlock,dite_eq_left p.property]
    rfl
  rw [(P.expandCycle H).order _ _ _ _ he,← List.append_assoc,List.getLast?_concat]
  rfl

theorem expand_next_inl (p : Fin m.positions) :
    (P.expandCycle H).next (.inl p) = m.expandLast H (m.W.next p) := by
  let j := m.X.owner p
  obtain ⟨u,v,w⟩ := List.append_of_mem ((P.tgt.owner j p).mpr rfl)
  let rest : List (m.expandPos H) := if h : m.crosses H p then [.inr ⟨p,h⟩] else []
  let f := m.expandBlock H
  have he : P.expandWords H j = u.flatMap f ++ .inl p :: (rest ++ v.flatMap f) := by
    rw [expandWords,w,List.flatMap_append,List.flatMap_cons]
    change _ ++ (([.inl p] ++ rest) ++ _) = _
    rw [List.append_assoc]; rfl
  have hs : .inl p :: ((rest ++ v.flatMap f) ++ u.flatMap f) = (p :: (v ++ u)).flatMap f := by
    rw [List.flatMap_cons,List.flatMap_append,List.append_assoc]
    change _ = ([.inl p] ++ rest) ++ _
    rw [List.append_assoc]; rfl
  rw [(P.expandCycle H).order _ _ _ _ he,P.order _ _ _ _ w]
  apply Option.some.inj
  rw [← List.getLast?_cons,hs,m.last_blocks,List.getLast?_cons]
  rfl

theorem expand_join (p : m.expandPos H) (t : ℕ)
    (ht : t < m.X.k (m.expandOwner H p)) :
    m.expandVertex H (reverseEnd (m.expandEnds H p t)) =
      m.expandVertex H (m.expandEnds H ((P.expandCycle H).next p) t) := by
  rcases p with p|p
  · have hn : t < m.X.k (m.X.owner (m.W.next p)) := by rw [m.W.same]; exact ht
    rw [P.expand_next_inl]
    change (m.X.vertex (reverseEnd (m.disks.endAt p t)),
      decide (m.X.label (reverseEnd (m.disks.endAt p t)) ∈ H)) = _
    rw [m.disks.joins p t ht,m.disks.label_end p t ht]
    unfold expandLast
    split
    · rename_i h
      rw [expandEnds,expandVertex]
      rw [m.cross_next] at h
      rcases h with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k]
    · rename_i h
      rw [expandEnds,expandVertex,Prod.mk.eta,m.disks.labels _ t hn]
      rw [m.cross_next] at h
      by_cases a : m.W.start (m.W.next p) ∈ H <;>
        by_cases b : m.X.opp (m.W.start p) ∈ H <;> simp [a,b] at h ⊢
  · rw [P.expand_next_inr]
    simp only [expandEnds,reverseEnd,expandVertex,Bool.not_not,Prod.mk.eta,
      m.disks.labels p.val t ht]

def expand (ess : m.Essential) :
    Plan (Fin m.vertices × Bool) (Fin m.edges ⊕ Fin m.vertices) (Fin m.letters ⊕ Unit)
      (Fin m.faces) (m.expandPos H) (Σ j : Fin m.faces, Fin (m.X.k j)) where
  vertex := m.expandVertex H
  label := m.expandLabel
  start := m.expandStart H
  ends := m.expandEnds H
  owner := m.expandOwner H
  k := m.X.k
  face := Equiv.refl _
  w := P.expandWords H
  cycle := P.expandCycle H
  nodup j := m.expand_unique H _ (P.tgt.unique j)
  pos := m.pos
  consistent := by
    rintro (e|v) b
    · simp only [expandLabel,m.disks.consistent,CyclicTowers.Counting.Diagram.letter,
        CyclicTowers.Counting.Diagram.opp,
        Equiv.apply_symm_apply]
    · rfl
  reads := by
    rintro (p|p) t ht
    · rw [expandEnds,expandLabel,Prod.mk.eta,m.disks.labels p t ht,expandStart]
    · rfl
  joins := P.expand_join H
  onto := by
    obtain ⟨v⟩ := m.has_vertex
    rintro (a|⟨⟩)
    · obtain ⟨⟨e,b⟩,_⟩ := m.incident ess v
      obtain ⟨f,hf⟩ := P.letters_onto e a
      exact ⟨.inl f,congrArg Sum.inl hf⟩
    · exact ⟨.inr v,rfl⟩

end Polygon
end WhiteheadDirect.Model
