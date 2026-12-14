import CyclicTowers.CWPair
import CyclicTowers.Topology

/-!
# Restricting an essential map across an unused bridge

The source is a finite Hausdorff CW complex. Its two closed subcomplexes
are joined by one embedded arc. We construct retractions onto both
pieces. For essentiality we glue nullhomotopies on their disjoint union
and use the homotopy extension property. The final map factors through
the bridge interval, for which we give an explicit contraction.
-/

open Topology CyclicTowers.Topology
open scoped unitInterval

namespace WhiteheadDirect

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CWComplex (Set.univ : Set Y)]
    (A B : CWComplex.Subcomplex (Set.univ : Set Y))

/-- The arc meets each piece exactly at its designated endpoint. -/
structure BridgeArc (e : C(I,Y)) : Prop where
  separate : Disjoint (A : Set Y) (B : Set Y)
  injective : Function.Injective e
  left : ∀ t, e t ∈ (A : Set Y) ↔ t = 0
  right : ∀ t, e t ∈ (B : Set Y) ↔ t = 1
  cover : ∀ y : Y, y ∈ (A : Set Y) ∨ y ∈ (B : Set Y) ∨ ∃ t, e t = y

def IsBridge : Prop := ∃ e, BridgeArc A B e

/-- The union subcomplex is constructed from the union of the cell sets
in each dimension. -/
private def pieces : CWComplex.Subcomplex (Set.univ : Set Y) where
  carrier := (A : Set Y) ∪ (B : Set Y)
  «I» n := A.I n ∪ B.I n
  closed' := A.closed.union B.closed
  union' := by
    rw [Set.empty_union, ← CWComplex.Subcomplex.union (E := A),
        ← CWComplex.Subcomplex.union (E := B)]
    ext y
    simp only [Set.mem_union,Set.mem_iUnion,Subtype.exists]
    constructor
    · rintro ⟨n,i,hi,h⟩
      rcases hi with ha|hb
      · exact .inl ⟨n,i,ha,h⟩
      · exact .inr ⟨n,i,hb,h⟩
    · rintro (⟨n,i,ha,h⟩|⟨n,i,hb,h⟩)
      · exact ⟨n,i,.inl ha,h⟩
      · exact ⟨n,i,.inr hb,h⟩

private def sumMaps {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    (l : C(X,Z)) (r : C(W,Z)) : C(X ⊕ W,Z) :=
  ⟨Sum.elim l r, continuous_sum_dom.mpr ⟨l.continuous,r.continuous⟩⟩

variable [T2Space Y] [CWComplex.Finite (Set.univ : Set Y)]

/-- A quotient presentation by the two pieces and the arc. Gluing
requires agreement only at the two endpoints. -/
private theorem glue_arc {e : C(I,Y)} (h : BridgeArc A B e)
    (l : C(A,Z)) (r : C(B,Z)) (m : C(I,Z))
    (hl : l ⟨e 0,(h.left 0).mpr rfl⟩ = m 0)
    (hr : r ⟨e 1,(h.right 1).mpr rfl⟩ = m 1) :
    ∃ g : C(Y,Z), (∀ a : A, g a.val = l a) ∧ (∀ b : B, g b.val = r b) ∧
      ∀ t, g (e t) = m t := by
  letI : CompactSpace Y := ⟨CyclicTowers.CWStage.finite_compact Set.univ⟩
  letI : CompactSpace A := isCompact_iff_compactSpace.mp A.closed.isCompact
  letI : CompactSpace B := isCompact_iff_compactSpace.mp B.closed.isCompact
  let q := sumMaps (incl (A : Set Y)) (sumMaps (incl (B : Set Y)) e)
  let f := sumMaps l (sumMaps r m)
  have onto : Function.Surjective q := by
    intro y
    rcases h.cover y with ha|hb|⟨t,rfl⟩
    · exact ⟨.inl ⟨y,ha⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨y,hb⟩),rfl⟩
    · exact ⟨.inr (.inr t),rfl⟩
  have quotient : IsQuotientMap q := IsQuotientMap.of_surjective_continuous onto q.continuous
  have apart (a : A) (b : B) : a.val ≠ b.val :=
    fun he => Set.disjoint_left.mp h.separate a.property (he.symm ▸ b.property)
  have atLeft (a : A) (t : I) (he : a.val = e t) : l a = m t := by
    obtain rfl := (h.left t).mp (he ▸ a.property)
    exact (congrArg l (Subtype.ext he)).trans hl
  have atRight (b : B) (t : I) (he : b.val = e t) : r b = m t := by
    obtain rfl := (h.right t).mp (he ▸ b.property)
    exact (congrArg r (Subtype.ext he)).trans hr
  have fact : Function.FactorsThrough f q := by
    rintro (a|b|t) (a'|b'|t') he
    · exact congrArg l (Subtype.ext he)
    · exact False.elim (apart a b' he)
    · exact atLeft a t' he
    · exact False.elim (apart a' b he.symm)
    · exact congrArg r (Subtype.ext he)
    · exact atRight b t' he
    · exact (atLeft a' t he.symm).symm
    · exact (atRight b' t he.symm).symm
    · exact congrArg m (h.injective he)
  have agrees := DFunLike.congr_fun (quotient.lift_comp f fact)
  exact ⟨quotient.lift f fact,fun a => agrees (.inl a),
    fun b => agrees (.inr (.inl b)),fun t => agrees (.inr (.inr t))⟩

/-- Collapsing the bridge and the opposite piece to the attaching point
gives a retraction onto either piece. -/
theorem bridge_retractions (h : IsBridge A B) :
    (∃ r : C(Y,A), r.comp (incl (A : Set Y)) = ContinuousMap.id A) ∧
    (∃ r : C(Y,B), r.comp (incl (B : Set Y)) = ContinuousMap.id B) := by
  obtain ⟨e,he⟩ := h
  let a : A := ⟨e 0,(he.left _).mpr rfl⟩
  let b : B := ⟨e 1,(he.right _).mpr rfl⟩
  obtain ⟨r,hr,-,-⟩ := glue_arc A B he (ContinuousMap.id A) (ContinuousMap.const B a)
    (ContinuousMap.const I a) rfl rfl
  obtain ⟨s,-,hs,-⟩ := glue_arc A B he (ContinuousMap.const A b) (ContinuousMap.id B)
    (ContinuousMap.const I b) rfl rfl
  exact ⟨⟨r,ContinuousMap.ext hr⟩,⟨s,ContinuousMap.ext hs⟩⟩

/-- Glue the homotopies on the disjoint pieces. Extend once over their
union so that neither prescribed homotopy is altered by the other. -/
private theorem extend_both (sep : Disjoint (A : Set Y) (B : Set Y))
    (f : C(Y,Z)) (l : C(I × A,Z)) (r : C(I × B,Z))
    (hl : ∀ a : A, l (0,a) = f a.val) (hr : ∀ b : B, r (0,b) = f b.val) :
    ∃ H : C(I × Y,Z), (∀ y, H (0,y) = f y) ∧
      (∀ t (a : A), H (t,a.val) = l (t,a)) ∧ ∀ t (b : B), H (t,b.val) = r (t,b) := by
  letI : CompactSpace Y := ⟨CyclicTowers.CWStage.finite_compact Set.univ⟩
  letI : CompactSpace A := isCompact_iff_compactSpace.mp A.closed.isCompact
  letI : CompactSpace B := isCompact_iff_compactSpace.mp B.closed.isCompact
  let U := pieces A B
  let aU : C(A,U) := ⟨fun a => ⟨a.val,Or.inl a.property⟩,continuous_subtype_val.subtype_mk _⟩
  let bU : C(B,U) := ⟨fun b => ⟨b.val,Or.inr b.property⟩,continuous_subtype_val.subtype_mk _⟩
  let q := sumMaps ((ContinuousMap.id I).prodMap aU) ((ContinuousMap.id I).prodMap bU)
  have onto : Function.Surjective q := by
    rintro ⟨t,y,hy⟩
    change y ∈ (A : Set Y) ∪ (B : Set Y) at hy
    rcases hy with ha|hb
    · exact ⟨.inl (t,⟨y,ha⟩),rfl⟩
    · exact ⟨.inr (t,⟨y,hb⟩),rfl⟩
  have quotient : IsQuotientMap q := IsQuotientMap.of_surjective_continuous onto q.continuous
  have inj : Function.Injective q := by
    rintro (a|b) (a'|b') he
    · exact congrArg Sum.inl (Prod.ext (congrArg (fun z : I × U => z.1) he)
        (Subtype.ext (congrArg (fun z : I × U => z.2.val) he)))
    · have eq : a.2.val = b'.2.val := congrArg (fun z : I × U => z.2.val) he
      exact False.elim (Set.disjoint_left.mp sep a.2.property (eq.symm ▸ b'.2.property))
    · have eq : b.2.val = a'.2.val := congrArg (fun z : I × U => z.2.val) he
      exact False.elim (Set.disjoint_left.mp sep a'.2.property (eq ▸ b.2.property))
    · exact congrArg Sum.inr (Prod.ext (congrArg (fun z : I × U => z.1) he)
        (Subtype.ext (congrArg (fun z : I × U => z.2.val) he)))
  have fact : Function.FactorsThrough (sumMaps l r) q := fun _ _ he =>
    congrArg (sumMaps l r) (inj he)
  let k := quotient.lift (sumMaps l r) fact
  have agrees := DFunLike.congr_fun (quotient.lift_comp (sumMaps l r) fact)
  have k0 : ∀ u : U, k (0,u) = f u.val := by
    rintro ⟨y,hy⟩
    change y ∈ (A : Set Y) ∪ (B : Set Y) at hy
    rcases hy with ha|hb
    · exact (agrees (.inl (0,⟨y,ha⟩))).trans (hl ⟨y,ha⟩)
    · exact (agrees (.inr (0,⟨y,hb⟩))).trans (hr ⟨y,hb⟩)
  obtain ⟨H,z,res⟩ := CyclicTowers.CWStage.subcomplex_extension U f k k0
  exact ⟨H,z,fun t a => (res t (aU a)).trans (agrees (.inl (t,a))),
    fun t b => (res t (bU b)).trans (agrees (.inr (t,b)))⟩

/-- Two null restrictions imply that the map itself is null. The final
map is constant on each of the two pieces, possibly at different values. -/
theorem bridge_null (h : IsBridge A B) {f : C(Y,Z)}
    (ha : (f.comp (incl (A : Set Y))).Nullhomotopic)
    (hb : (f.comp (incl (B : Set Y))).Nullhomotopic) : f.Nullhomotopic := by
  obtain ⟨e,he⟩ := h
  obtain ⟨z,⟨L⟩⟩ := ha
  obtain ⟨w,⟨R⟩⟩ := hb
  obtain ⟨H,h0,hl,hr⟩ := extend_both A B he.separate f L.toContinuousMap R.toContinuousMap
    L.apply_zero R.apply_zero
  obtain ⟨q,qa,qb,qe⟩ := glue_arc A B he (ContinuousMap.const A (0 : I))
    (ContinuousMap.const B (1 : I)) (ContinuousMap.id I) rfl rfl
  have left (a : A) : H (1,a.val) = z := (hl 1 a).trans (L.apply_one a)
  have right (b : B) : H (1,b.val) = w := (hr 1 b).trans (R.apply_one b)
  let m : C(I,Z) := H.comp ((ContinuousMap.const I (1 : I)).prodMk e)
  have factors (y : Y) : H (1,y) = (m.comp q) y := by
    change H (1,y) = H (1,e (q y))
    rcases he.cover y with hy|hy|⟨t,rfl⟩
    · have eq : q y = 0 := qa ⟨y,hy⟩
      rw [eq]
      exact (left ⟨y,hy⟩).trans (left ⟨e 0,(he.left _).mpr rfl⟩).symm
    · have eq : q y = 1 := qb ⟨y,hy⟩
      rw [eq]
      exact (right ⟨y,hy⟩).trans (right ⟨e 1,(he.right _).mpr rfl⟩).symm
    · rw [qe]
      rfl
  have hom : f.Homotopic (m.comp q) := ⟨⟨H,h0,factors⟩⟩
  let k : C(I × Y,I) := ⟨fun p => min (σ p.1) (q p.2),
    (unitInterval.continuous_symm.comp continuous_fst).min (q.continuous.comp continuous_snd)⟩
  have ctr : q.Nullhomotopic := by
    refine ⟨0,⟨⟨k,?_,?_⟩⟩⟩
    · intro y
      change min (σ 0) (q y) = q y
      rw [unitInterval.symm_zero]
      exact min_eq_right (q y).2.2
    · intro y
      change min (σ 1) (q y) = 0
      rw [unitInterval.symm_one]
      exact min_eq_left (q y).2.1
  obtain ⟨p,hp⟩ := ctr.comp_right m
  exact ⟨p,hom.trans hp⟩

theorem bridge_essential (h : IsBridge A B) {f : C(Y,Z)} (hf : ¬ f.Nullhomotopic) :
    ¬ (f.comp (incl (A : Set Y))).Nullhomotopic ∨
    ¬ (f.comp (incl (B : Set Y))).Nullhomotopic := by
  by_contra! both
  exact hf (bridge_null A B h both.1 both.2)

end WhiteheadDirect
