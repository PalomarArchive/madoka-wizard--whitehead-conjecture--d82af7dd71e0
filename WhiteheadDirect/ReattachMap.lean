import WhiteheadDirect.AttachEquiv

/-!
# Transporting maps between attachments

Compatible slides on the source and target give a map on the new spaces
which agrees with the prescribed map on the lower skeleta, preserves the
disk coordinates, and makes the projection square commute strictly.
-/

open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (Boundary)
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.AttachEquiv
variable {X Y U V J K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V] {n : ℕ}
  {a : Attachment X J n} {b : Attachment Y K n}
  {c : Attachment U J n} {d : Attachment V K n}
  (E : AttachEquiv c a)

include E in
/-- The new source is connected if the old one is. Each component
meets the connected image of the old space under the homotopy inverse. -/
theorem connected (hc : ConnectedSpace X) : ConnectedSpace U := by
  letI : ConnectedSpace X := hc
  have bridge (x : U) : connectedComponent x = connectedComponent (E.symm.map (E.map x)) := by
    let H := E.left_inv.some.toHomotopy.evalAt x
    exact connectedComponent_eq ((isPreconnected_range H.continuous).subset_connectedComponent
      ⟨1,H.target⟩ ⟨0,H.source⟩)
  haveI : PreconnectedSpace U := by
    rw [preconnectedSpace_iff_connectedComponent]
    intro x
    apply Set.eq_univ_of_forall
    intro y
    have h : E.symm.map (E.map y) ∈ connectedComponent (E.symm.map (E.map x)) :=
      (isPreconnected_range E.symm.map.continuous).subset_connectedComponent
        ⟨E.map x,rfl⟩ ⟨E.map y,rfl⟩
    rw [bridge x,connectedComponent_eq h,← bridge y]
    exact mem_connectedComponent
  exact ⟨hc.toNonempty.map E.symm.map⟩

/-- Slide both systems of attaching maps at once, preserving the projection.
No injectivity on the indexing sets or on the lower skeleta is required. -/
theorem reattachMap (D : AttachEquiv d b) (f : C(X,Y)) (F : C(a.lower,b.lower)) (i : J → K)
    (low : ∀ x : a.lower, f x.val = (F x).val)
    (hf : ∀ j z, f (a.chart j z) = b.chart (i j) z)
    (side : ∀ j t z, F (E.slide j (t,z)) = D.slide (i j) (t,z)) :
    ∃ g : C(U,V), (∀ x : c.lower, g x.val = (D.e.symm (F (E.e x))).val) ∧
      (∀ j z, g (c.chart j z) = d.chart (i j) z) ∧ f.comp E.equiv.toFun = D.map.comp g := by
  let l : C(c.lower,V) := ⟨fun x => (D.e.symm (F (E.e x))).val,
    continuous_subtype_val.comp (D.e.symm.continuous.comp (F.continuous.comp E.e.continuous))⟩
  have rim (j : J) (z : Disk n) (hz : ‖z.val‖ = 1) :
      d.chart (i j) z = l ⟨c.chart j z,c.boundary j z hz⟩ := by
    let w : Boundary n := ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact hz⟩
    have h := side j 1 w
    rw [(E.slide j).apply_one,(D.slide (i j)).apply_one] at h
    change F (E.e (Cells.attach c j w)) = D.e (Cells.attach d (i j) w) at h
    exact congrArg Subtype.val ((congrArg D.e.symm h).trans (D.e.symm_apply_apply _)).symm
  obtain ⟨g,gl,gd⟩ := Cells.glue c l (fun j => d.chart (i j)) rim
  refine ⟨g,gl,gd,E.natural D g f i gd hf ?_ ?_⟩
  · intro x
    refine ⟨D.e.symm (F (E.e x)),gl x,?_⟩
    rw [low,D.e.apply_symm_apply]
  · intro j t z
    rw [low,side]

end WhiteheadDirect.AttachEquiv
