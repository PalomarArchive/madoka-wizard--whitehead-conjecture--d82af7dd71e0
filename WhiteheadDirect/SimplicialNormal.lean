import WhiteheadDirect.SimplicialStars
import WhiteheadDirect.SimplicialReduce
import WhiteheadDirect.MeshNormal
import WhiteheadDirect.MarkedMinimal

/-!
# Unconditional initial normalization for simplicial subcomplexes

The simplicial ambient complex need not be finite or locally finite.
Compactness is used only for the domain. The statement also applies
to a space dominated up to homotopy by such a subcomplex.
-/
open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect
universe u

namespace Simplices
variable {K L : Type*} {J T : Type u} {D : Simplices K L} {M : Simplices J T}
    [ContractibleSpace M.Space] {A B : Stage.{u}}

theorem Inclusion.refinement (e : D.Inclusion M) (l : L) :
    ∃ y : M.Space, ∀ i, l ∈ D.sets i → y ∈ M.star (e.vertex i) := by
  obtain ⟨t,ht⟩ := e.faces l
  by_cases h : (D.face l).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨y,hy⟩ := M.refines t ⟨_,ht i hi⟩
    exact ⟨y,fun i h => hy _ (ht i h)⟩
  exact ⟨Classical.arbitrary _,fun i hi => (h ⟨i,hi⟩).elim⟩

theorem Inclusion.target (e : D.Inclusion M) (fb : CWComplex.Finite B.carrier)
    (a : C(B.carrier,D.Space)) (b : C(D.Space,B.carrier))
    (h : (b.comp a).Homotopic (ContinuousMap.id _)) : TriangularTarget B := by
  letI : CompactSpace B.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  obtain ⟨_,_,_,_,S,d,p,hp⟩ := D.finite_map a
  let q := b.comp (d.map.comp ⟨S.nerve.symm,S.nerve.symm.continuous⟩)
  have he : q.comp p = b.comp a := ContinuousMap.ext fun x => congrArg b (hp x)
  exact M.stars.target S.sets S.sets_ne (d.trans e).vertex (d.trans e).inj
    (d.trans e).refinement p q (he.symm ▸ h)

theorem Inclusion.normalize_map (e : D.Inclusion M) (fa : CWComplex.Finite A.carrier)
    (ca : ConnectedSpace A.carrier) (f : C(A.carrier,D.Space)) (hf : ¬ f.Nullhomotopic) :
    ∃ m : Model.{u}, m.Marked ∧ ∃ (p : C(A.carrier,m.src.carrier))
      (r : C(m.tgt.carrier,D.Space)), SourceProjection (A := A) (B := m.src) p ∧
        f.Homotopic (r.comp (m.f.comp p)) := by
  classical
  letI : CompactSpace A.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  obtain ⟨_,_,_,_,S,d,p,hp⟩ := D.finite_map f
  let q := d.map.comp ⟨S.nerve.symm,S.nerve.symm.continuous⟩
  have he : q.comp p = f := ContinuousMap.ext hp
  letI : LinearOrder J := linearOrderOfSTO WellOrderingRel
  let i := d.trans e
  letI := Mesh.order i.vertex i.inj
  have amb := M.stars.presentation S.sets i.vertex (Mesh.strict _ i.inj) i.refinement
  exact Nerve.normalize_map (A := A) S.sets_ne S.two amb fa ca f hf p q
    (by rw [he])

theorem Inclusion.null (e : D.Inclusion M) (coef : Coefficients)
    (fa : CWComplex.Finite A.carrier) (ca : ConnectedSpace A.carrier)
    (x : A.carrier) (hx : ¬ MapsOntoZ (FundamentalGroup A.carrier x))
    (f : C(A.carrier,D.Space)) : f.Nullhomotopic := by
  by_contra hf
  obtain ⟨m,mark,p,r,hp,comm⟩ := e.normalize_map (A := A) fa ca f hf
  exact essential_of_factor p r comm hf (mark.null coef ⟨p x,hp.pass x hx⟩)

end Simplices

/-- A relative simplicial replacement only concerns the target. It need
not give a triangulation of the original CW topology. -/
def SimplicialTarget (B : Stage.{u}) : Prop :=
  ∃ (K L J T : Type u) (D : Simplices K L) (M : Simplices J T),
    ContractibleSpace M.Space ∧ Nonempty (D.Inclusion M) ∧
      ∃ (a : C(B.carrier,D.Space)) (b : C(D.Space,B.carrier)),
        (b.comp a).Homotopic (ContinuousMap.id _)

theorem SimplicialTarget.triangular {B : Stage.{u}} (h : SimplicialTarget B)
    (fb : CWComplex.Finite B.carrier) : TriangularTarget B := by
  obtain ⟨_,_,_,_,_,_,hc,⟨e⟩,a,b,he⟩ := h
  exact e.target fb a b he

theorem SimplicialTarget.normalize {B A : Stage.{u}} (h : SimplicialTarget B)
    (fa : CWComplex.Finite A.carrier) (ca : ConnectedSpace A.carrier)
    (f : C(A.carrier,B.carrier)) :
    ∃ m : Model.{u}, m.Marked ∧ m.NormalForm A B f := by
  by_cases hf : f.Nullhomotopic
  · exact EmptyDiagram.normalize ca hf
  obtain ⟨_,_,_,_,_,_,hc,⟨e⟩,a,b,he⟩ := h
  have comm : f.Homotopic (b.comp (a.comp f)) := he.symm.comp (.refl f)
  have ha : ¬ (a.comp f).Nullhomotopic := by
    intro ht
    obtain ⟨z,hz⟩ := ht.comp_right b
    exact hf ⟨z,comm.trans hz⟩
  obtain ⟨m,mark,p,r,hp,hr⟩ := e.normalize_map (A := A) fa ca _ ha
  exact ⟨m,mark,p,b.comp r,hp,comm.trans ((ContinuousMap.Homotopic.refl b).comp hr)⟩

def SimplicialReplacement : Prop :=
  ∀ B : Stage.{u}, IsSubcomplexOfContractible B → CWComplex.Finite B.carrier → SimplicialTarget B

theorem SimplicialReplacement.construction (h : SimplicialReplacement.{u}) :
    PolygonalConstruction.{u} where
  normalize B hb fb _ fa ca f _ := (h B hb fb).normalize fa ca f

theorem SimplicialReplacement.rules (h : SimplicialReplacement.{u}) :
    PolygonalRules Model.Marked.{u} := h.construction.rules

theorem SimplicialReplacement.direct (h : SimplicialReplacement.{u}) (coef : Coefficients) :
    DirectTheorem.{u} := h.construction.direct coef

end WhiteheadDirect
