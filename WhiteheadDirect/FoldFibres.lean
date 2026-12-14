import WhiteheadDirect.FoldCell
import WhiteheadDirect.UnusedCell

/-!
# Open cells in an edge fold

An identification preserves the dimension of the open cell containing
each point. After discarding the second open edge, the projection is
injective on all remaining positive-dimensional open cells together.
-/

open Set Topology RelCWComplex
open scoped unitInterval
namespace WhiteheadDirect.EdgeMap

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

theorem oriented_symm (e : edge X) (b : Bool) (t : I) :
    oriented e (!b) t = oriented e b (unitInterval.symm t) := by
  cases b <;> simp

theorem oriented_reverse (e : edge X) (b : Bool) :
    oriented e (!b) 0 = oriented e b 1 := by
  rw [oriented_symm,unitInterval.symm_zero]

theorem oriented_range (e : edge X) (b : Bool) :
    Set.range (oriented e b) = closedCell 1 e := by
  have hr : Set.range (oriented e true) = closedCell 1 e := path_range e
  cases b with
  | true => exact hr
  | false =>
    rw [← hr]
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨unitInterval.symm t,(oriented_symm e true t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨unitInterval.symm t,(oriented_symm e false t).symm⟩

theorem oriented_notMem_openCell_iff (e : edge X) (b : Bool) (t : I) :
    oriented e b t ∉ openCell 1 e ↔ t = 0 ∨ t = 1 := by
  cases b with
  | true => exact path_notMem_openCell_iff e t
  | false =>
    rw [oriented_false,path_notMem_openCell_iff]
    constructor
    · rintro (h|h)
      · exact .inr (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_one.symm))
      · exact .inl (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_zero.symm))
    · rintro (rfl|rfl) <;> simp

/-- The index of a cell other than the discarded one-cell. -/
def kept (f : edge X) (n : ℕ) (i : cell (univ : Set X) n) : Prop :=
  (⟨n,i⟩ : Σ n, cell (univ : Set X) n) ≠ ⟨1,f⟩

variable {n k : ℕ} {i : cell (univ : Set X) n} {j : cell (univ : Set X) k}
  {x y : X} {e f : edge X} {b c : Bool} {t : I}

omit [T2Space X] in
private theorem index_unique (hx : x ∈ openCell n i) (hy : x ∈ openCell k j) :
    (⟨n,i⟩ : Σ n, cell (univ : Set X) n) = ⟨k,j⟩ := by
  by_contra hn
  exact (disjoint_openCell_of_ne hn).notMem_of_mem_left hx hy

private theorem endpoint_zero (hx : oriented e b t ∈ openCell n i)
    (ht : t = 0 ∨ t = 1) : n = 0 := by
  obtain ⟨v,hv⟩ : ∃ v : vertex X, oriented e b t = (point v).val := by
    cases b with
    | true =>
      obtain ⟨v,hv⟩ := endpoint e t ht
      exact ⟨v,congrArg Subtype.val hv⟩
    | false =>
      obtain ⟨v,hv⟩ := endpoint e (unitInterval.symm t) (by rcases ht with rfl|rfl <;> simp)
      exact ⟨v,congrArg Subtype.val hv⟩
  rw [hv] at hx
  have hv' : (point v).val ∈ openCell 0 v := map_zero_mem_openCell 0 v
  exact congrArg Sigma.fst (index_unique hx hv')

private theorem oriented_same_dimension (hx : oriented e b t ∈ openCell n i)
    (hy : oriented f c t ∈ openCell k j) : n = k := by
  by_cases ht : t = 0 ∨ t = 1
  · exact (endpoint_zero hx ht).trans (endpoint_zero hy ht).symm
  have hi : oriented e b t ∈ openCell 1 e := by
    by_contra hn
    exact ht ((oriented_notMem_openCell_iff e b t).mp hn)
  have hj : oriented f c t ∈ openCell 1 f := by
    by_contra hn
    exact ht ((oriented_notMem_openCell_iff f c t).mp hn)
  exact (congrArg Sigma.fst (index_unique hx hi)).trans
    (congrArg Sigma.fst (index_unique hy hj)).symm

private theorem kept_endpoint (hx : oriented f c t ∈ openCell n i) (hi : kept f n i) :
    n = 0 :=
  endpoint_zero hx ((oriented_notMem_openCell_iff f c t).mp
    ((disjoint_openCell_of_ne hi).notMem_of_mem_left hx))

variable [CompactSpace X] (h : QuotientMoves.EdgePair (oriented e b) (oriented f c))

theorem fold_dimension (hx : x ∈ openCell n i) (hy : y ∈ openCell k j)
    (hq : h.fold.proj x = h.fold.proj y) : n = k := by
  rcases (h.fold.fibers x y).mp hq with rfl|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
  · exact congrArg Sigma.fst (index_unique hx hy)
  · exact oriented_same_dimension hx hy
  · exact oriented_same_dimension hx hy

theorem fold_injective (hx : x ∈ openCell n i) (hy : y ∈ openCell k j)
    (hn : n ≠ 0) (hi : kept f n i) (hj : kept f k j)
    (hq : h.fold.proj x = h.fold.proj y) : x = y := by
  have hk : k ≠ 0 := (fold_dimension h hx hy hq) ▸ hn
  rcases (h.fold.fibers x y).mp hq with he|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
  · exact he
  · exact (hk (kept_endpoint hy hj)).elim
  · exact (hn (kept_endpoint hx hi)).elim

theorem fold_survivor (hx : x ∈ openCell 1 f) :
    ∃ y ∈ openCell 1 e, h.fold.proj y = h.fold.proj x := by
  have hr := openCell_subset_closedCell 1 f hx
  rw [← oriented_range f c] at hr
  obtain ⟨t,rfl⟩ := hr
  refine ⟨oriented e b t,?_,h.identify t⟩
  by_contra hn
  exact (oriented_notMem_openCell_iff f c t).mpr
    ((oriented_notMem_openCell_iff e b t).mp hn) hx

end WhiteheadDirect.EdgeMap
