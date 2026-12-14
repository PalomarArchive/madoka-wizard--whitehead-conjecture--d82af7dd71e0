import WhiteheadDirect.FoldNumber
import WhiteheadDirect.RetainedStage
import WhiteheadDirect.Polygon

/-!
# The actual competitor obtained by folding two edges

The projection, its codomain, its cells, and the change of numbering
are constructed from a coincidence in the labelled star. In particular
the target, the positions of every word and all face multiplicities
are preserved. No new model is supplied by the user of this theorem.
-/
open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

attribute [local instance] Stage.internal

structure FoldPlan {m : Model.{u}} [CompactSpace m.src.carrier]
    (S : SourceData m) (a b : m.End) where
  ess : m.Essential
  pair : QuotientMoves.EdgePair (m.walk S.edge a) (m.walk S.edge b)
  same : ∀ t, m.f (m.walk S.edge a t) = m.f (m.walk S.edge b t)
  diff : S.edge a.1 ≠ S.edge b.1
  v : ℕ
  e : ℕ
  d : EndFold m a b v e
  l : Fin v ≃ FoldCells.vertexImage pair.fold.proj
  fewer : e < m.edges
  vertices : ∀ i, (l (d.vert i)).val = pair.fold.proj (S.vertex i)

namespace FoldPlan

variable {m : Model.{u}} [CompactSpace m.src.carrier] {S : SourceData m} {a b : m.End}

theorem exists_plan (S : SourceData m) (ess : m.Essential)
    (base : m.X.vertex a = m.X.vertex b) (lab : m.X.label a = m.X.label b) (ne : a ≠ b) :
    Nonempty (FoldPlan S a b) := by
  let h := S.pair base lab ne
  have diff := S.distinct lab ne
  obtain ⟨v,e,d,l,lt,hv⟩ := S.numbers h ess
    (fun eq => diff (congrArg S.edge eq)) lab base
  exact ⟨⟨ess,h,S.equal_images lab,diff,v,e,d,l,lt,hv⟩⟩

variable (P : FoldPlan S a b)

theorem retained :
    RetainedCW P.pair.fold.proj (FoldCells.cells P.pair.fold.proj (S.edge b.1))
      (FoldCells.keep P.pair.fold.proj (S.edge b.1)) := by
  letI : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  exact FoldCells.retained (X := m.src.carrier) (e := S.edge a.1) (f := S.edge b.1)
    (b := a.2) (c := b.2) P.pair m.src.dim P.diff

def renumber : Fin P.e ≃ {i : RelCWComplex.cell m.src.carrier 1 // i ≠ S.edge b.1} :=
  P.d.number.trans (S.edge.subtypeEquiv (fun _ => S.edge.injective.ne_iff.symm))

def induced : C(P.retained.stage.carrier,m.tgt.carrier) :=
  (P.pair.induced m.f P.same).comp ⟨P.retained.homeo.symm,P.retained.homeo.symm.continuous⟩

theorem comm (x : m.src.carrier) :
    P.induced (P.retained.project x) = m.f x :=
  DFunLike.congr_fun (P.pair.comm m.f P.same) x

def model : Model.{u} where
  src := P.retained.stage
  tgt := m.tgt
  sf := P.retained.stageFinite
  sc := by
    letI := m.sc
    exact P.retained.ontoProject.connectedSpace P.retained.project.continuous
  tf := m.tf
  f := P.induced
  onto := by
    intro y
    obtain ⟨x,rfl⟩ := m.onto y
    exact ⟨_,P.comm x⟩
  dirs := m.dirs
  letters := m.letters
  vertices := P.v
  edges := P.e
  faces := m.faces
  positions := m.positions
  X := P.d.diagram
  W := P.d.words
  back := P.d.back
  disks := P.d.disks
  pos := m.pos
  incident := fun _ => P.d.incident P.ess
  vc := (Nat.card_congr P.l.symm).trans (Nat.card_fin _)
  ec := (Nat.card_congr P.renumber.symm).trans (Nat.card_fin _)
  fc := m.fc
  tv := m.tv
  te := m.te
  tj := m.tj

theorem afterFold (v : m.X.vertex a = m.X.vertex b) (lab : m.X.label a = m.X.label b)
    (ne : a ≠ b) : S.AfterFold P.model v lab ne :=
  ⟨P.retained.homeo,Homeomorph.refl _,fun _ => rfl⟩

theorem fold : Fold m P.model := by
  refine ⟨P.retained.project,ContinuousMap.id _,P.retained.ontoProject,
    P.pair.fold.transport_paths P.retained.homeo P.pair.paths,?_⟩
  exact ContinuousMap.ext fun x => (P.comm x).symm

theorem walk_eq (i : m.End) (t : I) :
    P.model.walk P.renumber (P.d.send i) t = P.retained.project (m.walk S.edge i t) := by
  refine (P.retained.oriented (P.renumber (P.d.send i).1) (P.d.send i).2 t).trans ?_
  exact congrArg P.retained.homeo (S.send_time P.pair P.d i t)

theorem face_eq (j : RelCWComplex.cell m.src.carrier 2) (z : OAI.EilenbergGanea.CWCover.Disk 2) :
    P.model.faceAt j z = P.retained.project (m.faceAt j z) :=
  P.retained.map_stage 2 j z.val

end FoldPlan
end WhiteheadDirect.Model
