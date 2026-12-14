import WhiteheadDirect.FoldFibres
import WhiteheadDirect.RetainedCW

/-!
# Cells of the canonical fold

A vertex of the quotient is an image of an old vertex. Retain one
representative in each fibre, every edge except the folded-away one,
and every face. The attaching maps are the original ones followed by
the projection, also when the two tips of the fold already coincide.
-/
open Set Metric Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.FoldCells
open EdgeMap RelCWComplex
universe u

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y]

def vertexImage (q : C(X,Y)) : Set Y := Set.range fun v : vertex X => q (point v).val

def cells (q : C(X,Y)) (f : edge X) : ℕ → Type u
  | 0 => vertexImage q
  | 1 => {e : edge X // e ≠ f}
  | n+2 => OldCell X (n+2)

def keep (q : C(X,Y)) (f : edge X) : ∀ n, cells q f n → OldCell X n
  | 0, v => (show ∃ i : vertex X, q (point i).val = (v : vertexImage q).val from
      (v : vertexImage q).property).choose
  | 1, e => (e : {e : edge X // e ≠ f}).val
  | _+2, i => i

theorem keep_eq (q : C(X,Y)) (f : edge X) (v : vertexImage q) :
    q (point (keep q f 0 v)).val = v.val := v.property.choose_spec

theorem keep_inj (q : C(X,Y)) (f : edge X) (n : ℕ) : Function.Injective (keep q f n) := by
  match n with
  | 0 =>
    intro i j h
    apply Subtype.ext
    exact (keep_eq q f i).symm.trans ((congrArg (fun v => q (point v).val) h).trans
      (keep_eq q f j))
  | 1 => exact fun _ _ he => Subtype.ext he
  | _+2 => exact Function.injective_id

theorem keep_other (q : C(X,Y)) (f : edge X) (n : ℕ) (i : cells q f n) :
    kept f n (keep q f n i) := by
  match n with
  | 0 => intro h; cases h
  | 1 =>
    have hn : keep q f 1 i ≠ f := (i : {e : edge X // e ≠ f}).property
    simp [kept,hn]
  | _+2 => intro h; cases h

theorem vertex_eq {x : X} {v : vertex X} (hx : x ∈ openCell 0 v) :
    x = (point v).val := by
  obtain ⟨z,_,rfl⟩ := hx
  rw [Subsingleton.elim z 0]
  rfl

variable [CompactSpace X] {e f : edge X} {b c : Bool}
    (h : QuotientMoves.EdgePair (oriented e b) (oriented f c))

theorem replace (ne : e ≠ f) (n : ℕ) (i : OldCell X n) (x : X) (hx : x ∈ openCell n i) :
    ∃ j : cells h.fold.proj f n, ∃ y ∈ openCell n (keep h.fold.proj f n j),
      h.fold.proj y = h.fold.proj x := by
  match n with
  | 0 =>
    rw [vertex_eq hx]
    let j : vertexImage h.fold.proj := ⟨_,Set.mem_range_self i⟩
    exact ⟨j,_,map_zero_mem_openCell 0 _,keep_eq _ f j⟩
  | 1 =>
    by_cases hi : i = f
    · subst i
      exact ⟨(⟨e,ne⟩ : {k : edge X // k ≠ f}),fold_survivor h hx⟩
    · exact ⟨(⟨i,hi⟩ : {k : edge X // k ≠ f}),x,hx,rfl⟩
  | _+2 => exact ⟨i,x,hx,rfl⟩

theorem injective (n : ℕ) (i : cells h.fold.proj f n) (k : ℕ) (j : cells h.fold.proj f k)
    (x y : X) (hx : x ∈ openCell n (keep h.fold.proj f n i))
    (hy : y ∈ openCell k (keep h.fold.proj f k j)) (he : h.fold.proj x = h.fold.proj y) :
    x = y := by
  by_cases hn : n = 0
  · have hk := (fold_dimension h hx hy he).symm.trans hn
    subst n k
    have hu := vertex_eq hx
    have hv := vertex_eq hy
    erw [hu,hv,keep_eq,keep_eq] at he
    obtain rfl : i = j := Subtype.ext he
    exact hu.trans hv.symm
  exact fold_injective h hx hy hn (keep_other _ _ _ _) (keep_other _ _ _ _) he

variable [CWComplex.Finite (univ : Set X)]

omit [CompactSpace X] in
theorem finite_cells (q : C(X,Y)) (f : edge X) (n : ℕ) : _root_.Finite (cells q f n) := by
  letI (k : ℕ) : _root_.Finite (OldCell X k) := FiniteType.finite_cell k
  match n with
  | 0 =>
    change _root_.Finite (Set.range fun v : vertex X => q (point v).val)
    infer_instance
  | 1 => exact Subtype.finite
  | _+2 => exact inferInstanceAs (_root_.Finite (OldCell X _))

theorem retained (hd : DimLETwo (univ : Set X)) (ne : e ≠ f) :
    RetainedCW h.fold.proj (cells h.fold.proj f) (keep h.fold.proj f) where
  finite := finite_cells _ _
  dim n hn := by
    match n with
    | 0 | 1 => omega
    | n+2 => exact hd (n+2) hn
  cover x := by
    have hx : x ∈ ⋃ n, ⋃ i : OldCell X n, openCell n i := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ _
    obtain ⟨n,hx⟩ := mem_iUnion.mp hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    exact ⟨n,replace h ne n i x hx⟩
  lower n i x hx := by
    obtain ⟨_,hh⟩ := CWComplex.cellFrontier_subset_finite_openCell n (keep h.fold.proj f n i)
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hh hx)
    obtain ⟨lt,hk⟩ := mem_iUnion.mp hk
    obtain ⟨j,hj⟩ := mem_iUnion.mp hk
    exact ⟨k,lt,replace h ne k j x (mem_iUnion.mp hj).choose_spec⟩
  inj := injective h
  emb := keep_inj _ _
  onto := h.fold.quotient.surjective

end WhiteheadDirect.FoldCells
