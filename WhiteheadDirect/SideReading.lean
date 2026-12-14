import WhiteheadDirect.ShortReading
import WhiteheadDirect.SideRose

/-!
# Reading a bridge restriction in the original presentation

The selected disks keep their entire ordered lists. Their signed
words therefore agree after inclusion of the new alphabet. The
ambient presentation is restricted once and then renumbered.
-/
namespace WhiteheadDirect
universe u

/-- A subpresentation may use arbitrary numberings of its chosen
letters and relators. Unused letters among the chosen ones are allowed. -/
theorem Ambient.on_indices {J A J' A' : Type} {r : J → FreeGroup A} {s : J' → FreeGroup A'}
    (h : Ambient.{u} r) (F : Finset J) (L : Finset A) (face : J' ≃ ↥F) (letter : A' ≃ ↥L)
    (compat : ∀ j, FreeGroup.map (fun a => (letter a).val) (s j) = r (face j).val) :
    Ambient.{u} s := by
  let t (j : F) := FreeGroup.map letter (s (face.symm j))
  have hr (j : J') : FreeGroup.map letter (s j) = t (face j) := by
    simp only [t,Equiv.symm_apply_apply]
  have hm : (FreeGroup.map (Subtype.val : L → A)).comp (FreeGroup.map letter) =
      FreeGroup.map (fun a => (letter a).val) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.map.of,FreeGroup.map.of]
  have hs : ∀ j : F, FreeGroup.map (Subtype.val : L → A) (t j) = r j.val := by
    intro j
    obtain ⟨i,rfl⟩ := face.surjective j
    rw [← hr,← MonoidHom.comp_apply,hm]
    exact compat i
  exact (h.restrict F L t hs).renumber face letter hr

namespace Model.TargetData

variable {m : Model.{u}} (T : TargetData m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (n : Model.{u})
    (face : Fin n.faces ≃ ↥F) (letter : Fin n.letters ≃ ↥L)
    (w : Fin n.faces → List (Fin n.positions)) (p : Fin n.positions → Fin m.positions)
    (hw : ∀ j, (w j).map p = T.positions (face j).val)
    (hd : ∀ q, m.X.direction.symm
      ((letter (n.X.letter (n.W.start q))).val,(n.X.direction (n.W.start q)).2) =
      m.W.start (p q))

include hw hd

theorem sideCompatible (j : Fin n.faces) :
    FreeGroup.map (fun a => (letter a).val) (readWord n.X ((w j).map n.W.start)) =
      readWord m.X ((T.positions (face j).val).map m.W.start) := by
  have signed_eq (q : Fin n.positions) :
      FreeGroup.map (fun a => (letter a).val) (signed n.X (n.W.start q)) =
        signed m.X (m.W.start (p q)) := by
    rw [← hd]
    simp only [signed,CyclicTowers.Counting.Diagram.letter,Equiv.apply_symm_apply]
    split <;> simp
  rw [← hw]
  induction w j with
  | nil => simp [readWord]
  | cons q l ih =>
    simp only [List.map_cons,readWord,List.prod_cons,map_mul] at ih ⊢
    rw [signed_eq,ih]

theorem sideAmbient :
    Ambient.{u} (fun j => readWord n.X ((w j).map n.W.start)) :=
  T.ambient.on_indices F L face letter (T.sideCompatible F L n face letter w p hw hd)

end Model.TargetData
end WhiteheadDirect
