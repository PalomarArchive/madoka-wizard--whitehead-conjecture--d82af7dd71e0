/-
The open-sheet argument adapts CyclicTowers.CyclicCover, itself based in part on
Kim Morrison's construction of the universal cover in TauCeti.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Apache 2.0, see LICENSE-TauCeti.
Source: TauCetiProject/TauCeti, commit 22551463964c5558f34eb05c0bf847b3daa36760,
TauCeti/AlgebraicTopology/UniversalCover/Covering.lean.
Changes: use endpoint-dependent homotopy classes with the path-extension
topology and include the empty fibers of a disconnected base.
-/
module

public import CyclicTowers.CWLocal

/-!
# A pointed universal covering

The space above x is the path-class cover of the component of x.
A continuous lift is obtained by concatenation, so two paths with equal
endpoints upstairs project to paths with equal classes downstairs.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace WhiteheadDirect.PathCover
universe u

variable {X : Type u} [TopologicalSpace X] {x : X}

structure Point (x : X) where
  base : X
  path : Path.Homotopic.Quotient x base

def root (x : X) : Point x := ⟨x, .refl x⟩

def step (z : Point x) {b : X} (p : Path z.base b) : Point x :=
  ⟨b, z.path.trans (.mk p)⟩

instance (x : X) : TopologicalSpace (Point x) where
  IsOpen S := ∀ z ∈ S, ∃ U : Set X, IsOpen U ∧ z.base ∈ U ∧
    ∀ {y : X} (p : Path z.base y), Set.range p ⊆ U → step z p ∈ S
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,trivial,fun _ _ => trivial⟩
  isOpen_inter := by
    intro S T hs ht z hz
    obtain ⟨U,hu,hzu,ha⟩ := hs z hz.1
    obtain ⟨V,hv,hzv,hb⟩ := ht z hz.2
    exact ⟨U ∩ V,hu.inter hv,⟨hzu,hzv⟩,fun p h =>
      ⟨ha p (h.trans inter_subset_left),hb p (h.trans inter_subset_right)⟩⟩
  isOpen_sUnion := by
    intro S hs z hz
    obtain ⟨U,hu,hz⟩ := Set.mem_sUnion.mp hz
    obtain ⟨V,hv,hzv,h⟩ := hs U hu z hz
    exact ⟨V,hv,hzv,fun p hp => Set.mem_sUnion.mpr ⟨U,hu,h p hp⟩⟩

theorem open_criterion {S : Set (Point x)} : IsOpen S ↔
    ∀ z ∈ S, ∃ U : Set X, IsOpen U ∧ z.base ∈ U ∧
      ∀ {y : X} (p : Path z.base y), Set.range p ⊆ U → step z p ∈ S := Iff.rfl

def proj (x : X) : C(Point x,X) :=
  ⟨Point.base,continuous_def.mpr fun U hU => open_criterion.mpr fun _ hz =>
    ⟨U,hU,hz,fun p h => h p.target_mem_range⟩⟩

theorem proj_open [LocallyPathConnectedSpace X] (x : X) : IsOpenMap (proj x) := by
  intro S hs
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨U,hu,hzu,h⟩ := open_criterion.mp hs z hz
  obtain ⟨V,⟨hv,hzv,hpc⟩,hvu⟩ := (isOpen_isPathConnected_basis z.base).mem_iff.mp
    (hu.mem_nhds hzu)
  refine Filter.mem_of_superset (hv.mem_nhds hzv) ?_
  intro y hy
  let j := hpc.joinedIn z.base hzv y hy
  exact ⟨_,h j.somePath (by rintro _ ⟨t,rfl⟩; exact hvu (j.somePath_mem t)),rfl⟩

open Path.Homotopic.Quotient

def sheet {a : X} (U : Set X) (m : Path.Homotopic.Quotient x a) : Set (Point x) :=
  {z | ∃ p : Path a z.base, Set.range p ⊆ U ∧ z.path = m.trans (mk p)}

theorem sheet_open {U : Set X} (hU : IsOpen U) {a : X} (m : Path.Homotopic.Quotient x a) :
    IsOpen (sheet U m) := by
  apply open_criterion.mpr
  rintro z ⟨p,hp,hn⟩
  refine ⟨U,hU,hp p.target_mem_range,?_⟩
  intro y q hq
  refine ⟨p.trans q, by erw [Path.trans_range]; exact Set.union_subset hp hq, ?_⟩
  change z.path.trans (mk q) = m.trans (mk (p.trans q))
  rw [hn,mk_trans,trans_assoc]

theorem covering [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X) (x : X) :
    IsCoveringMap (proj x) := by
  intro a
  obtain ⟨U,hu,ha,hpc,hthin⟩ := good a
  let S := (sheet U : Path.Homotopic.Quotient x a → Set (Point x))
  have allS : proj x ⁻¹' U ⊆ ⋃ i, S i := by
    intro z hz
    let j := hpc.joinedIn a ha z.base hz
    refine Set.mem_iUnion.mpr ⟨z.path.trans (mk j.somePath).symm, j.somePath,
      by rintro _ ⟨t,rfl⟩; exact j.somePath_mem t, ?_⟩
    rw [trans_assoc, symm_trans, trans_refl]
  let : TopologicalSpace (Path.Homotopic.Quotient x a) := ⊥
  let : DiscreteTopology (Path.Homotopic.Quotient x a) := ⟨rfl⟩
  cases isEmpty_or_nonempty (Path.Homotopic.Quotient x a) with
  | inl he =>
    have hh : proj x ⁻¹' U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨m, _⟩ := mem_iUnion.mp (allS hz)
      exact he.false m
    exact (IsEvenlyCovered.of_preimage_eq_empty (Path.Homotopic.Quotient x a)
      (hu.mem_nhds ha) hh).to_isEvenlyCovered_preimage
  | inr ne =>
    have sur (i : Path.Homotopic.Quotient x a) : (S i).SurjOn (proj x) U := by
      intro y hy
      let j := hpc.joinedIn a ha y hy
      exact ⟨⟨y,i.trans (mk j.somePath)⟩,
        ⟨j.somePath,by rintro _ ⟨t,rfl⟩; exact j.somePath_mem t,rfl⟩,rfl⟩
    have inj (i : Path.Homotopic.Quotient x a) : (S i).InjOn (proj x) := by
      rintro ⟨y,m⟩ ⟨p,hp,hm⟩ ⟨z,n⟩ ⟨q,hq,hn⟩ hyz
      change y = z at hyz
      subst z
      exact congrArg (Point.mk y) (hm.trans ((congrArg i.trans
        (Path.Homotopic.Quotient.eq.mpr (hthin p q hp hq))).trans hn.symm))
    have disj : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro z ⟨p,hp,hi⟩ ⟨q,hq,hj⟩
      rw [Path.Homotopic.Quotient.eq.mpr (hthin p q hp hq)] at hi
      have hh := congrArg (fun r => r.trans (mk q).symm) (hi.symm.trans hj)
      exact hij (by simpa only [trans_assoc,trans_symm,trans_refl] using hh)
    have op (i : Path.Homotopic.Quotient x a) {V : Set X} (hv : V ⊆ U) :
        IsOpen V ↔ IsOpen (proj x ⁻¹' V ∩ S i) := by
      refine ⟨fun h => (h.preimage (proj x).continuous).inter (sheet_open hu i),fun h => ?_⟩
      have hh := proj_open x _ h
      rwa [Set.image_preimage_inter,Set.inter_eq_left.mpr (hv.trans (sur i))] at hh
    let : Nonempty (X → Point x) := ⟨fun _ => root x⟩
    refine (IsEvenlyCovered.of_trivialization (t :=
      IsOpen.trivializationDiscrete S U hu op inj sur disj allS) ?_).to_isEvenlyCovered_preimage
    rw [IsOpen.trivializationDiscrete_baseSet]
    exact ha

section Lift

local instance iContractible : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩

local instance iLocal : LocallyPathConnectedSpace I :=
  Convex.locallyPathConnectedSpace ℝ (convex_Icc (0 : ℝ) 1)

private def init (γ : C(I,X)) (t : I) : Path (γ 0) (γ t) :=
  (PathConnectedSpace.somePath 0 t).map γ.continuous

private def along (γ : C(I,X)) (m : Path.Homotopic.Quotient x (γ 0)) (t : I) : Point x :=
  ⟨γ t,m.trans (mk (init γ t))⟩

private theorem along_continuous (γ : C(I,X)) (m : Path.Homotopic.Quotient x (γ 0)) :
    Continuous (along γ m) := by
  apply continuous_def.mpr
  intro S hs
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U,hu,hzu,h⟩ := open_criterion.mp hs (along γ m t) ht
  obtain ⟨V,⟨hv,htv,hpc⟩,hvu⟩ := (isOpen_isPathConnected_basis t).mem_iff.mp
    ((hu.preimage γ.continuous).mem_nhds (show t ∈ γ ⁻¹' U from hzu))
  refine Filter.mem_of_superset (hv.mem_nhds htv) ?_
  intro r hr
  let j := hpc.joinedIn t htv r hr
  let q := j.somePath.map γ.continuous
  have hq : Set.range q ⊆ U := by
    rintro _ ⟨s,rfl⟩
    exact hvu (j.somePath_mem s)
  have he : mk (init γ r) = (mk (init γ t)).trans (mk q) := by
    have hh := Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath 0 r) ((PathConnectedSpace.somePath 0 t).trans j.somePath)).map γ)
    rw [Path.map_trans,mk_trans] at hh
    exact hh
  have hz : along γ m r = step (along γ m t) q := by
    apply congrArg (Point.mk (γ r))
    change m.trans (mk (init γ r)) = (m.trans (mk (init γ t))).trans (mk q)
    rw [he,trans_assoc]
  exact (show along γ m r ∈ S from hz.symm ▸ h q hq)

private theorem lift_aux (γ : C(I,X)) {a b : X} (ha : γ 0 = a) (hb : γ 1 = b)
    (m : Path.Homotopic.Quotient x a) :
    ∃ L : C(I, Point x), L 0 = ⟨a,m⟩ ∧ L 1 = ⟨b,m.trans (mk ⟨γ,ha,hb⟩)⟩ ∧
      proj x ∘ L = γ := by
  subst a b
  refine ⟨⟨along γ m, along_continuous γ m⟩, ?_, ?_, rfl⟩
  · have hh : mk (init γ 0) = Path.Homotopic.Quotient.refl (γ 0) :=
      Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic
        (PathConnectedSpace.somePath (0 : I) 0) (Path.refl 0)).map γ)
    exact congrArg (Point.mk (γ 0)) ((congrArg m.trans hh).trans (trans_refl m))
  · let idPath : Path (0 : I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
    have hh := Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath (0 : I) 1) idPath).map γ)
    exact congrArg (Point.mk (γ 1)) (congrArg m.trans hh)

theorem lift {a b : X} (γ : Path a b) (m : Path.Homotopic.Quotient x a) :
    ∃ L : C(I, Point x), L 0 = ⟨a,m⟩ ∧ L 1 = ⟨b,m.trans (mk γ)⟩ ∧ proj x ∘ L = γ :=
  lift_aux γ.toContinuousMap γ.source γ.target m

end Lift

instance pathConnected (x : X) : PathConnectedSpace (Point x) := by
  have conn (z : Point x) : Joined (root x) z := by
    obtain ⟨a, ⟨γ⟩⟩ := z
    obtain ⟨L,h0,h1,_⟩ := lift γ (.refl x)
    rw [refl_trans] at h1
    exact ⟨⟨L,h0,h1⟩⟩
  exact ⟨⟨root x⟩,fun a b => (conn a).symm.trans (conn b)⟩

theorem projected_class [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X)
    {z w : Point x} (γ : Path z w) :
    z.path.trans (mk (γ.map (proj x).continuous)) = w.path := by
  obtain ⟨L,h0,h1,he⟩ := lift (γ.map (proj x).continuous) z.path
  have hh : (L : I → Point x) = γ :=
    (covering good x).eq_of_comp_eq L.continuous γ.continuous he 0 (h0.trans γ.source.symm)
  have ht : (⟨w.base, z.path.trans (mk (γ.map (proj x).continuous))⟩ : Point x) = w :=
    h1.symm.trans ((congrFun hh 1).trans γ.target)
  exact eq_of_heq (Point.mk.inj ht).2

theorem piOne [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X)
    (z : Point x) : Subsingleton (π_ 1 (Point x) z) := by
  suffices hh : Subsingleton (FundamentalGroup (Point x) z) from
    HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
  constructor
  rintro ⟨⟨γ⟩⟩ ⟨⟨δ⟩⟩
  suffices h : mk γ = mk δ from congrArg FundamentalGroup.fromPath h
  apply (covering good x).injective_path_homotopic_map z z
  have he := (projected_class good γ).trans (projected_class good δ).symm
  have hh := congrArg z.path.symm.trans he
  rw [← trans_assoc, ← trans_assoc, symm_trans, refl_trans, refl_trans] at hh
  exact hh

end WhiteheadDirect.PathCover
