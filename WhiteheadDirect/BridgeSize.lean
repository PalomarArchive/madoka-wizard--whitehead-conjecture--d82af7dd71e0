import WhiteheadDirect.Polygon
import WhiteheadDirect.UnusedCell

/-!
# The two sides of an unused edge

The sides contain every cell except the open bridge, each on exactly
one side. Both are connected retracts, and both have fewer edges than
the original finite complex.
-/

open Set Topology CyclicTowers.Topology
open scoped unitInterval

namespace WhiteheadDirect
open RelCWComplex
universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {A B : CWComplex.Subcomplex (univ : Set X)} {e : EdgeMap.edge X}
  (h : BridgeArc A B ((incl (EdgeMap.graph X)).comp (EdgeMap.path e)))

include h

theorem bridge_complement :
    (A : Set X) ∪ (B : Set X) = (openCell 1 e)ᶜ := by
  apply Subset.antisymm
  · intro x hx ho
    have hc := openCell_subset_closedCell 1 e ho
    rw [← EdgeMap.path_range e] at hc
    obtain ⟨t,rfl⟩ := hc
    apply (EdgeMap.path_notMem_openCell_iff e t).mpr _ ho
    exact hx.imp (h.left t).mp (h.right t).mp
  · intro x hx
    rcases h.cover x with ha|hb|⟨t,rfl⟩
    · exact .inl ha
    · exact .inr hb
    exact ((EdgeMap.path_notMem_openCell_iff e t).mp hx).imp (h.left t).mpr (h.right t).mpr

theorem bridge_omitted : e ∉ A.I 1 ∧ e ∉ B.I 1 := by
  have he := map_zero_mem_openCell 1 e
  have out : RelCWComplex.map 1 e 0 ∉ (A : Set X) ∪ (B : Set X) := by
    rw [bridge_complement h]
    exact notMem_compl_iff.mpr he
  exact ⟨fun ha => out (.inl (A.openCell_subset_of_mem ha he)),
    fun hb => out (.inr (B.openCell_subset_of_mem hb he))⟩

/-- This partition includes the vertices, even when one side consists
of a single isolated vertex after the bridge is removed. -/
theorem bridge_cell {n : ℕ} (i : cell (univ : Set X) n)
    (hi : (⟨n,i⟩ : Σ n, cell (univ : Set X) n) ≠ ⟨1,e⟩) :
    (i ∈ A.I n ∧ i ∉ B.I n) ∨ (i ∈ B.I n ∧ i ∉ A.I n) := by
  have hx := map_zero_mem_openCell n i
  have side : RelCWComplex.map n i 0 ∈ (A : Set X) ∪ (B : Set X) := by
    rw [bridge_complement h]
    exact (disjoint_openCell_of_ne hi).notMem_of_mem_left hx
  rcases side with ha|hb
  · left
    constructor
    · by_contra hn
      exact (A.disjoint_openCell_subcomplex_of_not_mem hn).notMem_of_mem_left hx ha
    · exact fun hB => h.separate.notMem_of_mem_left ha (B.openCell_subset_of_mem hB hx)
  · right
    constructor
    · by_contra hn
      exact (B.disjoint_openCell_subcomplex_of_not_mem hn).notMem_of_mem_left hx hb
    · exact fun hA => h.separate.notMem_of_mem_right hb (A.openCell_subset_of_mem hA hx)

variable [CWComplex.Finite (univ : Set X)]

theorem bridge_size :
    Nat.card (cell (A : Set X) 1) < Nat.card (EdgeMap.edge X) ∧
    Nat.card (cell (B : Set X) 1) < Nat.card (EdgeMap.edge X) := by
  classical
  letI : _root_.Finite (EdgeMap.edge X) := FiniteType.finite_cell 1
  letI := Fintype.ofFinite (EdgeMap.edge X)
  have smaller (S : CWComplex.Subcomplex (univ : Set X)) (hs : e ∉ S.I 1) :
      Nat.card (cell (S : Set X) 1) < Nat.card (EdgeMap.edge X) := by
    change Nat.card {i : EdgeMap.edge X // i ∈ S.I 1} < Nat.card (EdgeMap.edge X)
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt hs
  obtain ⟨ha,hb⟩ := bridge_omitted h
  exact ⟨smaller A ha,smaller B hb⟩

theorem bridge_connected [ConnectedSpace X] : ConnectedSpace A ∧ ConnectedSpace B := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := bridge_retractions A B ⟨_,h⟩
  have ontoA : Function.Surjective r := fun a => ⟨a.val,DFunLike.congr_fun hr a⟩
  have ontoB : Function.Surjective s := fun b => ⟨b.val,DFunLike.congr_fun hs b⟩
  exact ⟨ontoA.connectedSpace r.continuous,ontoB.connectedSpace s.continuous⟩

end WhiteheadDirect
