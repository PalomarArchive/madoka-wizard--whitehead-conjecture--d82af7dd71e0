import WhiteheadDirect.Plan
import WhiteheadDirect.OccurrenceList

/-!
# Numbering a realized plan by initial segments

Physical copies are never permuted within a face. The positions in
each list are reindexed in order, and vertices are recovered from the
actual endpoints of the numbered edges.
-/
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

variable {V E L J R K : Type}
namespace Plan
variable {W : Plan V E L J R K}

structure Index (W : Plan V E L J R K) where
  v : ℕ
  e : ℕ
  l : ℕ
  d : ℕ
  j : ℕ
  r : ℕ
  vert : Fin v ≃ V
  edge : Fin e ≃ E
  letter : Fin l ≃ L
  dir : Fin d ≃ Fin l × Bool
  face : Fin j ≃ J
  pos : Fin r ≃ R
  lists : OccurrenceList pos (fun p => face.symm (W.owner (pos p))) (fun a => W.w (face a))

theorem index (W : Plan V E L J R K) [Finite V] [Finite E] [Finite L] [Finite J] [Finite R] :
    Nonempty W.Index := by
  let f := (Finite.equivFin J).symm
  let p := (Finite.equivFin R).symm
  have mem (j : Fin (Nat.card J)) (a : R) :
      a ∈ W.w (f j) ↔ ∃ q, p q = a ∧ f.symm (W.owner (p q)) = j := by
    rw [W.cycle.mem]
    constructor
    · intro h
      exact ⟨p.symm a,p.apply_symm_apply _,by rw [p.apply_symm_apply,h,f.symm_apply_apply]⟩
    · rintro ⟨q,rfl,h⟩
      exact f.symm_apply_eq.mp h
  have ne (j : J) : W.w j ≠ [] := by
    obtain ⟨x,hx⟩ := W.cycle.nonempty j
    exact List.ne_nil_of_mem ((W.cycle.mem _ _).mpr hx)
  obtain ⟨C⟩ := OccurrenceList.exists_list p _ _ p.injective mem (fun j => W.nodup _) (fun j => ne _)
  exact ⟨⟨_,_,_,_,_,_,(Finite.equivFin V).symm,(Finite.equivFin E).symm,
    (Finite.equivFin L).symm,(Finite.equivFin (Fin (Nat.card L) × Bool)).symm,f,p,C⟩⟩

namespace Index

variable (C : W.Index) (S : W.Space.{u})

def graph : GraphIndex S.A.stage (Fin C.v) (Fin C.e) :=
  ⟨C.vert.trans S.A.vertices,C.edge.trans S.A.edges⟩

def k (j : Fin C.j) := W.k (C.face j)

def cells : (Σ j : Fin C.j, Fin (C.k j)) ≃ K :=
  (Equiv.sigmaCongr C.face (fun _ => Equiv.refl _)).trans W.face

def faces := C.cells.trans S.A.faces

def decode (a : E × Bool) : Fin C.e × Bool := (C.edge.symm a.1,a.2)
def name (a : L × Bool) : Fin C.d := C.dir.symm (C.letter.symm a.1,a.2)

theorem walk (a : E × Bool) (t : I) :
    (C.graph S).walk (C.decode a) t = (S.A.base (W.walk S.G a t)).val := by
  rcases a with ⟨e,_|_⟩ <;>
    simp only [GraphIndex.walk,graph,decode,Equiv.trans_apply,C.edge.apply_symm_apply]
  · exact S.A.path e (unitInterval.symm t)
  · exact S.A.path e t

def table : WordMap S.A.stage (Fin C.v) (Fin C.e) (Fin C.d) (Fin C.l)
    (Fin C.j) (Fin C.r) where
  graph := C.graph S
  dir := C.dir
  label a := C.name (W.label (C.edge a.1,a.2))
  start p := C.name (W.start (C.pos p))
  owner p := C.face.symm (W.owner (C.pos p))
  k := C.k
  ends p t := C.decode (W.ends (C.pos p) t)
  word := C.lists.word
  cycle := C.lists.cycle
  consistent e b := by simp only [name,W.consistent,Equiv.apply_symm_apply]
  reads p t h := by
    change t < W.k (C.face (C.face.symm _)) at h
    rw [C.face.apply_symm_apply] at h
    simp only [decode,Equiv.apply_symm_apply,Prod.mk.eta,W.reads _ _ h]
  path j k s := S.A.disks.chart (C.cells ⟨j,k⟩) (Rose.square s 0)
  closed j k := S.sides _ 1 0 (.inr (.inl rfl))
  follows j k p u v word t s time := by
    rw [C.walk]
    apply S.bottom (C.face j) k (C.pos p) (u.map C.pos) (v.map C.pos) _ t s
    · simpa only [← C.lists.map j,List.length_map] using time
    · rw [← C.lists.map j,word,List.map_append,List.map_cons]

variable (sc : ConnectedSpace S.A.stage.carrier) (e : E)

def model : Model.{u} where
  src := S.A.stage
  tgt := S.B.stage
  sf := S.A.finite
  sc := sc
  tf := S.B.finite
  f := S.f
  onto := S.onto
  dirs := C.d
  letters := C.l
  vertices := C.v
  edges := C.e
  faces := C.j
  positions := C.r
  X := (C.table S).diagram
  W := (C.table S).words
  back := (C.table S).back
  disks := (C.table S).disks
  pos j := W.pos (C.face j)
  incident _ := (C.graph S).onto S.A.finite sc (C.edge.symm e)
  vc := (Nat.card_congr (C.graph S).vert.symm).trans (Nat.card_fin _)
  ec := (Nat.card_congr (C.graph S).edge.symm).trans (Nat.card_fin _)
  fc := by
    rw [← Nat.card_congr (C.faces S),Nat.card_sigma]
    simp only [Nat.card_fin]
    rfl
  tv := S.B.tv
  te := S.B.te.trans ((Nat.card_congr C.letter.symm).trans (Nat.card_fin _))
  tj := S.B.tj.trans ((Nat.card_congr C.face.symm).trans (Nat.card_fin _))

end Index
end Plan
end WhiteheadDirect
