import WhiteheadDirect.Subrose
import WhiteheadDirect.RoseSubcomplex
import WhiteheadDirect.QuotientMoves

/-!
# One reading of the target works for all balanced collapses

The word for a face is obtained by listing its actual occurrences.
Every point on its attaching path lies at the vertex or on a recorded
edge. This pointwise condition is stronger than an identity in a free
group, where a detour across an unrecorded edge could cancel.
-/
open Topology CyclicTowers.Topology CyclicTowers.Counting
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable {m : Model.{u}}

/-- The ambient presentation can be infinite. It is supplied once,
independently of the family of supports to be collapsed. -/
structure TargetData (m : Model.{u}) where
  positions : Fin m.faces → List (Fin m.positions)
  owner : ∀ j p, p ∈ positions j ↔ m.X.owner p = j
  unique : ∀ j, (positions j).Nodup
  disks : Attachment m.tgt.carrier (Fin m.faces) 2
  marking : Rose.Marking disks
    (fun j => readWord m.X ((positions j).map m.W.start))
  trace : ∀ j t, marking.loop j t = marking.pt ∨
    ∃ p ∈ positions j, ∃ s : I, marking.b.edge (m.X.letter (m.W.start p)) s = marking.loop j t
  ambient : Ambient.{u} (fun j => readWord m.X ((positions j).map m.W.start))

namespace TargetData

variable (T : TargetData m)

def presented : Presented.{u} m.X where
  words j := (T.positions j).map m.W.start
  recorded := by
    intro j i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact ⟨p,(m.W.occurs _ _).mpr rfl,(T.owner j p).mp hp⟩
  ambient := T.ambient

theorem support (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters))
    (h : Supported m.X F L) : T.marking.Supported F L := by
  intro j t
  rcases T.trace j.val t with he|⟨p,hp,s,hs⟩
  · exact .inl (congrArg Subtype.val he)
  · have hl := h j.val j.property (m.X.letter (m.W.start p)) p
      ((m.W.occurs _ _).mpr rfl) ((T.owner j.val p).mp hp)
    exact .inr ⟨⟨_,hl⟩,s,congrArg Subtype.val hs⟩

theorem closed (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters))
    (h : Supported m.X F L) : IsClosed (T.marking.selected F L) :=
  letI := Rose.Charts.cw T.marking
  (T.marking.subcomplex F L (T.support F L h)).closed

/-- Only the cell structure, markings and counts on the canonical output
remain to be supplied. The CW structure on the domain of the target
projection can be chosen to be the one built from the given charts. -/
def AfterCollapse (mark : Model.{u} → Prop)
    (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters)) (h : Supported m.X F L) : Prop :=
  ContractibleSpace (T.marking.selected F L) →
    ∃ n : Model.{u}, mark n ∧ n.height ≤ m.height ∧
      n.complexity = deleteProfile m.X F L ∧ ComponentModel m n (T.closed F L h)

theorem collapse {mark : Model.{u} → Prop}
    {F : Finset (Fin m.faces)} {L : Finset (Fin m.letters)} {h : Supported m.X F L}
    (create : T.AfterCollapse mark F L h)
    (s : F → FreeGroup L) (compat : Compatible m.X T.presented.words F L s) :
    Collapse mark m s (deleteProfile m.X F L) := by
  let c := Rose.Charts.cw T.marking
  letI : CWComplex (Set.univ : Set m.tgt.carrier) := c
  have hd : DimLETwo (Set.univ : Set m.tgt.carrier) :=
    Rose.Charts.no_cells (J := Fin m.faces) (L := Fin m.letters)
  let D := T.marking.subcomplex F L (T.support F L h)
  let a := T.marking.attachmentPart F L (T.support F L h)
  have read : Nonempty (Rose.Marking a s) :=
    T.marking.restrictPart F L (T.support F L h) s compat
  exact ⟨c,T.marking.finiteCW,hd,D,
    ⟨T.marking.selected F L,inferInstance,a,read,⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩,
    fun hc => by
      obtain ⟨n,marked,le,eq,model⟩ := create hc
      obtain ⟨p,q,sq⟩ := model.square
      exact ⟨n,p,q,marked,le,eq,sq⟩⟩

end TargetData
end WhiteheadDirect.Model
