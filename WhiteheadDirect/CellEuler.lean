import WhiteheadDirect.CellRank
import WhiteheadDirect.Period
import WhiteheadDirect.EdgeMap
import WhiteheadDirect.Model

/-!
# An Euler bound for finite two-dimensional CW spaces

A weight gives a circle map on the graph. Every two-cell records one
integer obstruction. Vanishing of those obstructions gives an extension
to the whole space. If the fundamental group has no infinite cyclic
quotient, the extension lifts and the weight is a vertex gradient.
-/

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
noncomputable section
namespace WhiteheadDirect
namespace CellEuler
open EdgeMap
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [CWComplex.Finite (univ : Set X)]

def obstruction (hd : DimLETwo (univ : Set X)) :
    (edge X → ℤ) →+ (RelCWComplex.cell (univ : Set X) 2 → ℤ) where
  toFun w j := Period.period ((phi w).comp (Cells.attach (actualAttachment 2 hd) j))
  map_zero' := by
    funext j
    rw [map_zero]
    exact map_zero Period.period
  map_add' w v := by
    funext j
    rw [map_add]
    exact map_add Period.period ((phi w).comp (Cells.attach (actualAttachment 2 hd) j))
      ((phi v).comp (Cells.attach (actualAttachment 2 hd) j))

variable [ConnectedSpace X] [LocallyPathConnectedSpace X]

theorem exact_at_edges (hd : DimLETwo (univ : Set X)) (x : X)
    (hn : ¬ MapsOntoZ (FundamentalGroup X x)) :
    CellRank.ExactAtEdges left right (obstruction hd) := by
  intro w hw
  let a := actualAttachment 2 hd
  have hp (j) : Period.period ((phi w).comp (Cells.attach a j)) = 0 := congrFun hw j
  choose d h using fun j => Period.extend _ (hp j)
  obtain ⟨f,hl,_⟩ := Cells.glue a (phi w) d
    (fun j z hz => h j ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact hz⟩)
  obtain ⟨g,hg⟩ := Period.lift x hn f
  exact potential w (g.comp (incl a.lower)) (fun y => (hg y.val).trans (hl y))

theorem bound (hd : DimLETwo (univ : Set X)) (x : X)
    (hn : ¬ MapsOntoZ (FundamentalGroup X x)) :
    Nat.card (edge X) < Nat.card (vertex X) + Nat.card (RelCWComplex.cell (univ : Set X) 2) := by
  classical
  letI : Nonempty (vertex X) := vertex_nonempty hd x
  letI (n : ℕ) : Finite (RelCWComplex.cell (univ : Set X) n) :=
    RelCWComplex.FiniteType.finite_cell n
  letI (n : ℕ) : Fintype (RelCWComplex.cell (univ : Set X) n) := Fintype.ofFinite _
  exact CellRank.bound (exact_at_edges hd x hn)

end CellEuler

theorem Model.euler_unconditional (m : Model) (z : m.NoZ) :
    Fintype.card (Fin m.edges) < Fintype.card (Fin m.vertices) + ∑ j, m.X.k j := by
  obtain ⟨x,hx⟩ := z
  letI := m.src.internal
  letI : CWComplex.Finite (univ : Set m.src.carrier) := Model.finite_internal _ m.sf
  letI := m.sc
  letI := m.src.localPathConnected
  have he : Nat.card (RelCWComplex.cell m.src.carrier 1) <
      Nat.card (RelCWComplex.cell m.src.carrier 0) +
      Nat.card (RelCWComplex.cell m.src.carrier 2) :=
    CellEuler.bound (X := m.src.carrier) m.src.dim x hx
  rw [m.ec,m.vc,m.fc] at he
  simpa only [Fintype.card_fin] using he

end WhiteheadDirect
