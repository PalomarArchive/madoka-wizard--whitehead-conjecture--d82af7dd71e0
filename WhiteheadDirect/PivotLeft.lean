import WhiteheadDirect.PivotGraph
import WhiteheadDirect.PivotLists
import WhiteheadDirect.PivotScale
import WhiteheadDirect.PlanDrop
import WhiteheadDirect.OriginalGraph

/-!
# The original source as a quotient of the expanded source

Every connecting edge maps to its old vertex. All original oriented
edges retain their parameters. The corresponding change of time on each
expanded disk thus forgets exactly the inserted positions.
-/

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (H : Finset (Fin m.dirs)) (ess : m.Essential)
  (S : (P.expand H ess).Space.{u}) (d : Scale (P.expandWords H) (m.oldKeep H))

theorem leftSource :
    ∃ p : C(S.A.stage.carrier,m.src.carrier), ForestCollapse p ∧
      (∀ j z, p (S.A.disks.chart j z) = m.faceAt (P.face j) (Pause.phi (d.time j.1) z)) ∧
      (∀ (a : m.End) t, p (S.A.base ((P.expand H ess).walk S.G (.inl a.1,a.2) t)).val =
        m.walk P.src.edge a t) ∧
      (∀ v t, p (S.A.base (S.G.path (.inr v) t)).val = P.src.vertex v) := by
  let F := P.originalGraph ess
  let b := actualAttachment (X := m.src.carrier) 2 m.src.dim
  let base : F.space ≃ₜ b.lower := Homeomorph.refl _
  obtain ⟨g⟩ := (m.oldDrop H).map S.G F
  have edge (a : m.End) (t : I) :
      (base (g.f ((P.expand H ess).walk S.G (.inl a.1,a.2) t))).val =
        m.walk P.src.edge a t := by
    obtain ⟨h,hh⟩ := m.oldDrop_keep H a.1
    have hg := g.keep ⟨.inl a.1,h⟩ (if a.2 then t else σ t)
    rw [hh] at hg
    exact (congrArg (fun x => (base x).val) hg).trans (CancelMap.walk_old P a t)
  have erased (p : m.expandPos H) (t : ℕ) (_ : t < m.X.k (m.expandOwner H p))
      (h : m.oldKeep H p = false) : (m.expandEnds H p t).1 ∈ (m.oldDrop H).R := by
    rcases p with p|p
    · contradiction
    · exact trivial
  have retain (j : Fin m.faces) (k : Fin (m.X.k j)) (p : m.expandPos H) (u v)
      (w : (P.expand H ess).w j = u ++ p :: v) (hp : m.oldKeep H p = true)
      (t s : I) (time : (s : ℝ) * ((((P.expand H ess).w j).filter (m.oldKeep H)).length : ℝ) =
        ((v.filter (m.oldKeep H)).length : ℝ) + (t : ℝ)) :
      m.faceAt (P.face ⟨j,k⟩) (Rose.square s 0) =
        (base (g.f ((P.expand H ess).walk S.G (m.expandEnds H p k.val) t))).val := by
    obtain ⟨q,x,y,rfl,word,hr⟩ := keep_interval _ (P.old_list H ess j) p u v w hp t s time
    exact (P.bottom j k q x y word t s hr).trans (edge (m.disks.endAt q k.val) t).symm
  have sides (a : RelCWComplex.cell m.src.carrier 2) (s r : I)
      (h : s = 0 ∨ s = 1 ∨ r = 1) : b.chart a (Rose.square s r) = b.chart a (Rose.square 0 0) := by
    obtain ⟨j,rfl⟩ := P.face.surjective a
    exact P.sides j s r h
  obtain ⟨p,hp,hd,hf⟩ := S.drop (D := m.oldDrop H) g b base P.face (m.oldKeep H)
    d.time d.ne d.mono d.zero d.one d.scale erased retain sides
  refine ⟨p,hf,hd,fun a t => (hp _).trans (edge a t),?_⟩
  intro v t
  have he := g.erase ⟨.inr v,trivial⟩ t
  exact (hp _).trans ((congrArg (fun x => (base x).val) he).trans (P.originalGraph_point ess v))

end WhiteheadDirect.Model.Polygon
