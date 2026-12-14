import WhiteheadDirect.ConseqRose

/-!
# An explicit finite bouquet

The l-th loop lies in the l-th coordinate plane. Its first coordinate
is positive away from the endpoints and its second coordinate divided
by its first recovers the time. The separate vertex summand also covers
the empty alphabet.
-/

open Set Topology
open scoped unitInterval

namespace WhiteheadDirect.Rose

theorem compact_graph {X : Type*} [TopologicalSpace X] {L : Type} [Finite L]
    {x : X} (b : Bouquet L x) : CompactSpace X :=
  b.quotient.surjective.compactSpace b.quotient.continuous

theorem graph (L : Type) [Finite L] :
    ∃ (B : Set (L → ℝ × ℝ)) (x : B), x.val = 0 ∧ Nonempty (Bouquet L x) := by
  classical
  let u : I → ℝ := fun t => (t : ℝ) * (1 - (t : ℝ))
  let E : L → I → (L → ℝ × ℝ) := fun l t => Pi.single l (u t,u t * (t : ℝ))
  have onAxis (l : L) (t : I) : E l t l = (u t,u t * (t : ℝ)) :=
    Pi.single_eq_same _ _
  have offAxis {l k : L} (h : l ≠ k) (t : I) : E k t l = 0 :=
    Pi.single_eq_of_ne h _
  have zero (l : L) (t : I) (ht : u t = 0) : E l t = 0 := by
    funext k
    by_cases hk : k = l
    · subst k
      rw [onAxis,ht,zero_mul]
      rfl
    · exact offAxis hk t
  have cont (l : L) : Continuous (E l) := by
    apply continuous_pi
    intro k
    by_cases h : k = l
    · subst k
      simp only [onAxis]
      unfold u
      fun_prop
    · simp only [offAxis h]
      exact continuous_const
  let B : Set (L → ℝ × ℝ) := {y | y = 0 ∨ ∃ l t, E l t = y}
  let x : B := ⟨0,Or.inl rfl⟩
  let path (l : L) : Path x x :=
    ⟨⟨fun t => ⟨E l t,Or.inr ⟨l,t,rfl⟩⟩,(cont l).subtype_mk _⟩,
      Subtype.ext (zero l 0 (by simp [u])),Subtype.ext (zero l 1 (by simp [u]))⟩
  refine ⟨B,x,rfl,⟨⟨path,?_,?_,?_⟩⟩⟩
  · apply IsQuotientMap.of_surjective_continuous
    · rintro ⟨y,hy⟩
      rcases hy with rfl|⟨l,t,rfl⟩
      · exact ⟨.inl (),rfl⟩
      · exact ⟨.inr ⟨l,t⟩,rfl⟩
    · exact continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun l => (path l).continuous⟩
  · intro l t he
    have hz : E l t l = 0 := congrFun (congrArg Subtype.val he) l
    rw [onAxis] at hz
    have ht : (t : ℝ) * (1 - (t : ℝ)) = 0 := congrArg Prod.fst hz
    rcases mul_eq_zero.mp ht with h|h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext (sub_eq_zero.mp h).symm)
  · intro l k s t away he
    have hs : u s ≠ 0 := fun h => away (Subtype.ext (zero l s h))
    have same : E l s l = E k t l := congrFun (congrArg Subtype.val he) l
    rw [onAxis] at same
    have eq : l = k := by
      by_contra hn
      rw [offAxis hn] at same
      exact hs (congrArg Prod.fst same)
    subst k
    rw [onAxis] at same
    obtain ⟨hu,hv⟩ := Prod.mk.inj same
    rw [← hu] at hv
    exact ⟨rfl,Subtype.ext (mul_left_cancel₀ hs hv)⟩

end WhiteheadDirect.Rose
