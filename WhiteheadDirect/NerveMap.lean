module

public import WhiteheadDirect.Nerve

/-!
# Maps between geometric nerves

A refinement sends each barycentric weight to the containing set.
The resulting coordinates are finite sums over the fibres of the
refinement, including empty fibres.
-/

@[expose] public section

open Set Topology
open scoped Classical
noncomputable section
namespace WhiteheadDirect.Nerve

variable {X J K : Type*} [Fintype J] [Fintype K] {V : J → Set X} {U : K → Set X}
    (φ : J → K) (h : ∀ j, V j ⊆ U (φ j))

def weights (y : Nerve V) (k : K) := ∑ j, if φ j = k then y.val j else 0

omit [Fintype K] in
private theorem positive (y : Nerve V) (k : K) :
    0 < weights φ y k ↔ ∃ j, φ j = k ∧ 0 < y.val j := by
  constructor
  · intro hp
    by_contra hn
    have hz : weights φ y k = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      split
      · rename_i he
        exact le_antisymm (not_lt.mp fun ha => hn ⟨j,he,ha⟩) (y.property.1 _)
      · rfl
    exact hp.ne hz.symm
  · rintro ⟨j,rfl,hj⟩
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j,Finset.mem_univ _,?_⟩
    · split
      · exact y.property.1 _
      · exact le_rfl
    · rwa [ite_eq_left rfl]

include h in
theorem weights_mem (y : Nerve V) : weights φ y ∈ Nerve U := by
  have hn (k : K) : 0 ≤ weights φ y k := by
    refine Finset.sum_nonneg fun j _ => ?_
    split
    · exact y.property.1 _
    · exact le_rfl
  obtain ⟨x,hx⟩ := y.property.2.2
  refine ⟨hn,?_,x,?_⟩
  · unfold weights
    rw [Finset.sum_comm]
    simpa using y.property.2.1
  · intro k hk
    obtain ⟨j,rfl,hj⟩ := (positive φ y k).mp (lt_of_le_of_ne (hn k) (Ne.symm hk))
    exact h j (hx j hj.ne')

def map (h : ∀ j, V j ⊆ U (φ j)) : C(Nerve V,Nerve U) where
  toFun y := ⟨weights φ y,weights_mem φ h y⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine continuous_finsetSum _ fun j _ => ?_
    by_cases hj : φ j = k
    · simp only [hj,ite_true]
      exact (continuous_apply j).comp continuous_subtype_val
    · simp only [ite_eq_right hj]
      exact continuous_const

theorem map_apply (y : Nerve V) (k : K) :
    (map φ h y).val k = ∑ j, if φ j = k then y.val j else 0 := rfl

theorem map_mem_iff (y : Nerve V) (k : K) :
    map φ h y ∈ star U k ↔ ∃ j, φ j = k ∧ y ∈ star V j :=
  positive φ y k

theorem map_star (j : J) (y : Nerve V) (hy : y ∈ star V j) :
    map φ h y ∈ star U (φ j) :=
  (map_mem_iff φ h y (φ j)).mpr ⟨j,rfl,hy⟩

end WhiteheadDirect.Nerve
