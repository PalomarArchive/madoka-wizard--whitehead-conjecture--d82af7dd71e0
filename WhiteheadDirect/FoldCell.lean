import WhiteheadDirect.QuotientMoves

/-!
# Oriented one-cells give foldable pairs

The characteristic map of a one-cell may identify its endpoints. No
other coincidences are possible, and two distinct open cells are disjoint.
-/

open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage WhiteheadDirect.Rose
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.EdgeMap

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

private def parameter (b : Bool) : I ≃ₜ I :=
  if b then Homeomorph.refl I else unitInterval.symmHomeomorph

/-- Increasing chart parameter for the positive orientation, decreasing for the other. -/
def oriented (e : edge X) (b : Bool) : C(I,X) :=
  ((incl (graph X)).comp (path e)).comp ⟨parameter b,(parameter b).continuous⟩

@[simp] theorem oriented_true (e : edge X) (t : I) :
    oriented e true t = (path e t).val := rfl

@[simp] theorem oriented_false (e : edge X) (t : I) :
    oriented e false t = (path e (unitInterval.symm t)).val := rfl

private def coord (b : Bool) (t : I) : Disk 1 :=
  TwoSphere.pack (fun _ : Fin 1 => parameter b t)

private theorem coord_time (b : Bool) (t : I) :
    Charts.time (coord b t) = parameter b t :=
  congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => parameter b t)) 0

private theorem ends (b : Bool) (t : I) (h : (coord b t).val ∈ sphere 0 1) :
    t = 0 ∨ t = 1 := by
  have he := Charts.time_boundary (coord b t) h
  rw [coord_time] at he
  cases b with
  | true => exact he
  | false =>
    rcases he with h|h
    · exact .inr ((parameter false).injective (h.trans unitInterval.symm_one.symm))
    · exact .inl ((parameter false).injective (h.trans unitInterval.symm_zero.symm))

private theorem coincidence {e f : edge X} {b c : Bool} {s t : I}
    (h : oriented e b s = oriented f c t) :
    (e = f ∧ parameter b s = parameter c t) ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  let x := coord b s
  let y := coord c t
  change RelCWComplex.map 1 e x.val = RelCWComplex.map 1 f y.val at h
  by_cases hx : x.val ∈ sphere 0 1
  · have hy : y.val ∈ sphere 0 1 :=
      boundary_of_mem_skel 1 f y (h ▸ RelCWComplex.cellFrontier_subset_skeletonLT 1 e
        ⟨x.val,hx,rfl⟩)
    exact .inr ⟨ends _ _ hx,ends _ _ hy⟩
  have hy : y.val ∉ sphere 0 1 := by
    intro hy
    exact hx (boundary_of_mem_skel 1 e x (h.symm ▸
      RelCWComplex.cellFrontier_subset_skeletonLT 1 f ⟨y.val,hy,rfl⟩))
  have hxo : x.val ∈ ball 0 1 := lt_of_le_of_ne x.property hx
  have hyo : y.val ∈ ball 0 1 := lt_of_le_of_ne y.property hy
  have hef : e = f := by
    by_contra hn
    exact (RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set X)) (by simp [hn] :
      (⟨1,e⟩ : Σ n,RelCWComplex.cell (univ : Set X) n) ≠ ⟨1,f⟩)).notMem_of_mem_left
        ⟨x.val,hxo,rfl⟩ ⟨y.val,hyo,h.symm⟩
  subst f
  have he : x = y := Subtype.ext ((RelCWComplex.map 1 e).injOn
    (by simpa [RelCWComplex.source_eq] using hxo)
    (by simpa [RelCWComplex.source_eq] using hyo) h)
  exact .inl ⟨rfl,(coord_time b s).symm.trans
    ((congrArg Charts.time he).trans (coord_time c t))⟩

theorem edgePair {e f : edge X} {b c : Bool} (ne : e ≠ f)
    (common : oriented e b 0 = oriented f c 0) :
    QuotientMoves.EdgePair (oriented e b) (oriented f c) := by
  refine ⟨common,?_,?_⟩
  · rintro s t (h | h)
    · exact (coincidence h).imp_left fun a => (parameter b).injective a.2
    · exact (coincidence h).imp_left fun a => (parameter c).injective a.2
  · exact fun _ _ h => (coincidence h).resolve_left fun a => ne a.1

end WhiteheadDirect.EdgeMap
