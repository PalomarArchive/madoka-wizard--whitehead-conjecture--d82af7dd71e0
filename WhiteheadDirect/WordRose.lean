import WhiteheadDirect.WordRoseSpace
import WhiteheadDirect.RoseGraph

/-!
# A finite presentation complex with exact signed edge intervals

The marked quotient determines a finite CW structure whose cells are
the bouquet point, the letters and the prescribed faces. All charts
retain their original square coordinates on passing to the stage.
-/

open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

namespace WordRose.Presentation
open Rose.Charts

variable {J L : Type} [Finite J] [Finite L]
  {X : Type u} [TopologicalSpace X] [T2Space X]
  {w : J → List (L × Bool)} (A : WordRose.Presentation X w)

def stage : Stage.{u} where
  ambient := X
  carrier := univ
  cw := cw A.marking
  dim := no_cells (J := J) (L := L)

theorem finite : CWComplex.Finite A.stage.carrier := A.marking.finiteCW

end WordRose.Presentation

open Reattachment WordRose in
theorem wordRose {J L : Type} [Finite J] [Finite L] (w : J → List (L × Bool))
    (ne : ∀ j, w j ≠ []) : Nonempty (WordRose.{u} J L w) := by
  obtain ⟨B,x,_,⟨b⟩⟩ := Rose.graph L
  letI := Rose.compact_graph b
  obtain ⟨p,hp⟩ := paths b w ne
  let R := Gluing.realize (rim p)
  let e : R.space ≃ₜ ULift.{u} R.space := Homeomorph.ulift.symm
  let A := realizeWords b w ne hp R e
  let h : R.space ≃ₜ A.stage.carrier := e.trans (Homeomorph.Set.univ _).symm
  let C := realizeWords b w ne hp R h
  exact ⟨⟨A.stage,A.finite,C.disks,C.marking.pt,C.marking.b,
    C.marking.loop,C.marking.bottom,C.marking.sides,C.interval⟩⟩

end WhiteheadDirect
