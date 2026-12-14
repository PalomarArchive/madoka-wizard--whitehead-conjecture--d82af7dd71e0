import WhiteheadDirect.CompactSupport
import CyclicTowers.Realization
import CyclicTowers.CWPair

/-!
The compact-image step in §1. We work inside the original ambient CW
complex throughout. Thus passing to a finite target does not need any
general assertion about homotopy invariance of the class of subcomplexes.
-/
open Set Topology CyclicTowers.Topology
namespace WhiteheadDirect
universe u

section FiniteHull
open RelCWComplex
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

theorem finite_of_compact (h : IsCompact C) : CWComplex.Finite C := by
  apply CWComplex.finite_of_finite_cells
  apply Set.finite_univ_iff.mp
  apply (finite_setOf_nonempty_inter_openCell_of_isCompact (C := C) h).subset
  rintro ⟨n,i⟩ -
  exact ⟨_,openCell_subset_complex _ _ (map_zero_mem_openCell n i),map_zero_mem_openCell n i⟩

private theorem finite_hull_aux (S : CWComplex.Subcomplex C) (k : ℕ)
    (K : Set X) (hK : IsCompact K) (hs : K ⊆ S)
    (below : ∀ x ∈ K, ∃ n < k, ∃ i : cell C n, x ∈ openCell n i) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ L ⊆ S ∧
      ∀ x ∈ L, ∃ n, ∃ i : cell C n, x ∈ openCell n i ∧ openCell n i ⊆ L := by
  induction k generalizing K with
  | zero =>
    have : K = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨n,h,-⟩ := below x hx
      exact Nat.not_lt_zero n h
    subst K
    exact ⟨∅,isCompact_empty,subset_rfl,hs,fun x hx => False.elim hx⟩
  | succ k ih =>
    let A := {a : Σ n, cell C n | (K ∩ openCell a.1 a.2).Nonempty}
    have hfin : A.Finite := finite_setOf_nonempty_inter_openCell_of_isCompact hK
    letI : _root_.Finite A := hfin
    have inS (a : A) : closedCell a.val.1 a.val.2 ⊆ S := by
      apply S.closedCell_subset_of_mem
      by_contra hn
      obtain ⟨x,hx,hy⟩ := a.property
      exact disjoint_left.mp (S.disjoint_openCell_subcomplex_of_not_mem hn) hy (hs hx)
    have dim (a : A) : a.val.1 ≤ k := by
      obtain ⟨x,hx,hy⟩ := a.property
      obtain ⟨n,hn,i,hi⟩ := below x hx
      have he : a.val = ⟨n,i⟩ := eq_of_not_disjoint_openCell
        (not_disjoint_iff.mpr ⟨x,hy,hi⟩)
      rw [he]
      exact Nat.lt_succ_iff.mp hn
    let U := ⋃ a : A, cellFrontier a.val.1 a.val.2
    have hu : IsCompact U := isCompact_iUnion fun _ => isCompact_cellFrontier
    have us : U ⊆ S := iUnion_subset fun a => (cellFrontier_subset_closedCell _ _).trans (inS a)
    have ul : ∀ x ∈ U, ∃ n < k, ∃ i : cell C n, x ∈ openCell n i := by
      intro x hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      obtain ⟨_,hf⟩ := CWComplex.cellFrontier_subset_finite_openCell a.val.1 a.val.2
      obtain ⟨n,hm⟩ := mem_iUnion.mp (hf ha)
      obtain ⟨lt,hm⟩ := mem_iUnion.mp hm
      obtain ⟨j,hj⟩ := mem_iUnion.mp hm
      exact ⟨n,lt_of_lt_of_le lt (dim a),j,(mem_iUnion.mp hj).choose_spec⟩
    obtain ⟨L,hl,sub,ls,full⟩ := ih U hu us ul
    let V := ⋃ a : A, closedCell a.val.1 a.val.2
    have hv : IsCompact V := isCompact_iUnion fun _ => isCompact_closedCell
    refine ⟨L ∪ V,hl.union hv,?_,union_subset ls (iUnion_subset inS),?_⟩
    · intro x hx
      obtain ⟨n,_,i,hi⟩ := below x hx
      exact Or.inr (mem_iUnion.mpr ⟨⟨⟨n,i⟩,x,hx,hi⟩,openCell_subset_closedCell n i hi⟩)
    · have old : ∀ x ∈ L, ∃ n, ∃ i : cell C n, x ∈ openCell n i ∧ openCell n i ⊆ L ∪ V := by
        intro x hx
        obtain ⟨n,i,hi,ho⟩ := full x hx
        exact ⟨n,i,hi,ho.trans subset_union_left⟩
      rintro x (hx|hx)
      · exact old x hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      rw [← cellFrontier_union_openCell_eq_closedCell] at ha
      rcases ha with hf|ho
      · exact old x (sub (mem_iUnion.mpr ⟨a,hf⟩))
      exact ⟨_,_,ho,fun _ hy => Or.inr (mem_iUnion.mpr
        ⟨a,openCell_subset_closedCell _ _ hy⟩)⟩

theorem finite_hull (S : CWComplex.Subcomplex C) (hd : DimLETwo C)
    (K : Set X) (hK : IsCompact K) (hs : K ⊆ S) :
    ∃ T : CWComplex.Subcomplex C, CWComplex.Finite (T : Set X) ∧ K ⊆ T ∧ (T : Set X) ⊆ S := by
  have below : ∀ x ∈ K, ∃ n < 3, ∃ i : cell C n, x ∈ openCell n i := by
    intro x hx
    have hm := S.subset_complex (hs hx)
    rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hm
    obtain ⟨n,hn⟩ := mem_iUnion.mp hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    exact ⟨n,by by_contra! h; exact (hd n (by omega)).false i,i,hi⟩
  obtain ⟨L,hL,kl,ls,full⟩ := finite_hull_aux S 3 K hK hs below
  let T : CWComplex.Subcomplex C :=
    { carrier := L
      I := fun n => {i : cell C n | openCell n i ⊆ L}
      closed' := hL.isClosed
      union' := by
        rw [empty_union]
        refine Subset.antisymm (iUnion_subset fun _ => iUnion_subset fun j => j.property) ?_
        intro x hx
        obtain ⟨n,i,hi,sub⟩ := full x hx
        exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨i,sub⟩,hi⟩⟩ }
  exact ⟨T,finite_of_compact (C := (T : Set X)) hL,kl,ls⟩

end FiniteHull

theorem finite_target {A B : Stage.{u}} (hB : IsSubcomplexOfContractible B)
    (hf : CWComplex.Finite A.carrier) (f : C(A.carrier,B.carrier)) :
    ∃ T : Stage.{u}, IsSubcomplexOfContractible T ∧ CWComplex.Finite T.carrier ∧
      ∃ (g : C(A.carrier,T.carrier)) (r : C(T.carrier,B.carrier)), f = r.comp g := by
  obtain ⟨E,_,_,_,_,hd,S,rfl⟩ := hB
  letI : CompactSpace A.carrier := isCompact_iff_compactSpace.mp
    (CyclicTowers.CWStage.finite_compact A.carrier)
  let K := range (fun x => (f x).val)
  have hc : IsCompact K := isCompact_range (continuous_subtype_val.comp f.continuous)
  obtain ⟨T,ht,hk,ts⟩ := finite_hull S hd K hc (range_subset_iff.mpr fun x => (f x).property)
  let g : C(A.carrier,(T : Set E)) :=
    ⟨fun x => ⟨(f x).val,hk (mem_range_self x)⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  exact ⟨subspaceStage hd T,⟨E,inferInstance,inferInstance,inferInstance,inferInstance,hd,T,rfl⟩,ht,g,⟨inclusion ts,continuous_inclusion ts⟩,rfl⟩

end WhiteheadDirect
