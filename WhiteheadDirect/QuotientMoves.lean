import WhiteheadDirect.Moves

/-!
# Quotient spaces for folds and component collapses

The quotient of two oriented edges identifies their points at equal
times. In the balanced collapse the target identifies a closed set and
the source identifies each path component of its preimage separately.
The compact Hausdorff quotient spaces, their fibers, the induced maps
and the path conditions are constructed here. The polygonal applications
at the end require marked realizations of these topological quotients.
-/

open Set Topology CyclicTowers.Topology
open scoped unitInterval

namespace WhiteheadDirect
noncomputable section
universe u v

namespace QuotientMoves

/-- A compact Hausdorff quotient, including its precise fibers. -/
structure Projection (X : Type u) [TopologicalSpace X] (R : X → X → Prop) where
  space : Type u
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [hausdorff : T2Space space]
  proj : C(X,space)
  quotient : IsQuotientMap proj
  fibers : ∀ x y, proj x = proj y ↔ R x y

attribute [instance] Projection.top Projection.compact Projection.hausdorff

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed equivalence relation makes the projection closed. Disjoint
fibers can then be separated by saturated open neighborhoods. -/
private theorem quotient_t2 [CompactSpace X] [T2Space X] {q : C(X,Y)}
    (hq : IsQuotientMap q) (rel : IsClosed {z : X × X | q z.1 = q z.2}) :
    T2Space Y := by
  have closed : IsClosedMap q := by
    intro S hS
    apply ((isQuotientMap_iff_isClosed.mp hq).2 _).mpr
    have eq : q ⁻¹' (q '' S) = Prod.snd '' ({z : X × X | q z.1 = q z.2} ∩ Prod.fst ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨x,hx,he⟩
        exact ⟨(x,y),⟨he,hx⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨he,hx⟩,rfl⟩
        exact ⟨x,hx,he⟩
    rw [eq]
    exact ((rel.inter (hS.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  have fibers (y : Y) : IsClosed {x | q x = y} := by
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact rel.preimage (continuous_id.prodMk (continuous_const (y := x)))
  apply (t2Space_iff Y).mpr
  intro y z ne
  have dis : Disjoint {x | q x = y} {x | q x = z} :=
    Set.disjoint_left.mpr fun _ hy hz => ne (Eq.trans (Eq.symm hy) hz)
  obtain ⟨U,V,hu,hv,sy,sz,d⟩ := normal_separation (fibers y) (fibers z) dis
  refine ⟨(q '' Uᶜ)ᶜ,(q '' Vᶜ)ᶜ,(closed _ hu.isClosed_compl).isOpen_compl,
    (closed _ hv.isClosed_compl).isOpen_compl,?_,?_,Set.disjoint_left.mpr ?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (sy he)
  · rintro ⟨x,hx,he⟩
    exact hx (sz he)
  · intro w hw hw'
    obtain ⟨x,rfl⟩ := hq.surjective w
    exact Set.disjoint_left.mp d
      (show x ∈ U from Classical.byContradiction fun hn => hw ⟨x,hn,rfl⟩)
      (show x ∈ V from Classical.byContradiction fun hn => hw' ⟨x,hn,rfl⟩)

/-- The setoid quotient with its quotient topology. -/
def projectionOfClosed [CompactSpace X] [T2Space X] (R : X → X → Prop)
    (equiv : Equivalence R) (closed : IsClosed {z : X × X | R z.1 z.2}) :
    Projection X R := by
  let s : Setoid X := ⟨R,equiv⟩
  let q : C(X,Quotient s) := ⟨Quotient.mk s,continuous_quotient_mk'⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have eq (x y : X) : q x = q y ↔ R x y := Quotient.eq
  letI : CompactSpace (Quotient s) := hq.surjective.compactSpace q.continuous
  letI : T2Space (Quotient s) := quotient_t2 hq (by simpa only [eq] using closed)
  exact { space := Quotient s, proj := q, quotient := hq, fibers := eq }

namespace Projection
variable {R : X → X → Prop} (p : Projection X R)

def descend (f : C(X,Y)) (h : ∀ x y, R x y → f x = f y) : C(p.space,Y) :=
  p.quotient.lift f fun x y he => h x y ((p.fibers x y).mp he)

theorem descend_comp (f : C(X,Y)) (h : ∀ x y, R x y → f x = f y) :
    (p.descend f h).comp p.proj = f :=
  p.quotient.lift_comp f _

theorem descend_unique (f : C(X,Y)) (h : ∀ x y, R x y → f x = f y)
    (g : C(p.space,Y)) (he : g.comp p.proj = f) : g = p.descend f h := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨x,rfl⟩ := p.quotient.surjective y
  exact DFunLike.congr_fun (he.trans (p.descend_comp f h).symm) x

end Projection

section Fold

/-- Characteristic paths for two distinct oriented edges. Either or both
may be loops. Only the endpoints may be identified, and the initial
vertices agree. -/
structure EdgePair (a b : C(I,X)) : Prop where
  common : a 0 = b 0
  regular : ∀ s t, a s = a t ∨ b s = b t →
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)
  separate : ∀ s t, a s = b t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

/-- A fold identifies the two traversals pointwise. -/
def foldRelation (a b : C(I,X)) (x y : X) : Prop :=
  x = y ∨ (∃ t, a t = x ∧ b t = y) ∨ ∃ t, b t = x ∧ a t = y

private theorem fold_relation_iff {a b : C(I,X)} {x y : X} :
    foldRelation a b x y ↔
      x = y ∨ ∃ t, (a t = x ∨ b t = x) ∧ (a t = y ∨ b t = y) := by
  constructor
  · rintro (eq|⟨t,hx,hy⟩|⟨t,hx,hy⟩)
    · exact .inl eq
    · exact .inr ⟨t,.inl hx,.inr hy⟩
    · exact .inr ⟨t,.inr hx,.inl hy⟩
  · rintro (eq|⟨t,hx|hx,hy|hy⟩)
    · exact .inl eq
    · exact .inl (hx.symm.trans hy)
    · exact .inr (.inl ⟨t,hx,hy⟩)
    · exact .inr (.inr ⟨t,hx,hy⟩)
    · exact .inl (hx.symm.trans hy)

private def initial (a : C(I,X)) (s : I) : Path (a 0) (a s) :=
  ⟨⟨fun t => a (min t s),a.continuous.comp (continuous_id.min continuous_const)⟩,
    congrArg a (min_eq_left s.property.1),congrArg a (min_eq_right s.property.2)⟩

namespace EdgePair

variable {a b : C(I,X)} (h : EdgePair a b)

include h in
private theorem sameTime {x : X} {s t : I} (hs : s ≠ 0) (ht : t ≠ 0)
    (hx : a s = x ∨ b s = x) (hy : a t = x ∨ b t = x) : s = t := by
  have ends (he : (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) : s = t :=
    (he.1.resolve_left hs).trans (he.2.resolve_left ht).symm
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (h.regular s t (.inl (hx.trans hy.symm))).elim id ends
  · exact ends (h.separate s t (hx.trans hy.symm))
  · exact ends (h.separate t s (hy.trans hx.symm)).symm
  · exact (h.regular s t (.inr (hx.trans hy.symm))).elim id ends

include h in
theorem equivalence : Equivalence (foldRelation a b) := by
  refine ⟨fun x => .inl rfl,?_,?_⟩
  · intro x y he
    rw [fold_relation_iff] at he ⊢
    rcases he with eq|⟨t,hx,hy⟩
    · exact .inl eq.symm
    · exact .inr ⟨t,hy,hx⟩
  · intro x y z xy yz
    by_cases hxy : x = y
    · exact hxy.symm ▸ yz
    by_cases hyz : y = z
    · exact hyz ▸ xy
    obtain ⟨s,hx,hy⟩ := (fold_relation_iff.mp xy).resolve_left hxy
    obtain ⟨t,hy',hz⟩ := (fold_relation_iff.mp yz).resolve_left hyz
    have hs : s ≠ 0 := by
      rintro rfl
      rw [h.common,or_self] at hx hy
      exact hxy (hx.symm.trans hy)
    have ht : t ≠ 0 := by
      rintro rfl
      rw [h.common,or_self] at hy' hz
      exact hyz (hy'.symm.trans hz)
    obtain rfl := h.sameTime hs ht hy hy'
    exact fold_relation_iff.mpr (.inr ⟨s,hx,hz⟩)

private theorem closed [T2Space X] (a b : C(I,X)) :
    IsClosed {z : X × X | foldRelation a b z.1 z.2} := by
  have eq : {z : X × X | foldRelation a b z.1 z.2} =
      diagonal X ∪ (Set.range (fun t => (a t,b t)) ∪ Set.range (fun t => (b t,a t))) := by
    ext z
    simp only [Set.mem_setOf,foldRelation,Set.mem_union,Set.mem_range,Set.mem_diagonal_iff,
      Prod.ext_iff]
  rw [eq]
  exact isClosed_diagonal.union
    ((isCompact_range (a.continuous.prodMk b.continuous)).isClosed.union
      (isCompact_range (b.continuous.prodMk a.continuous)).isClosed)

variable [CompactSpace X] [T2Space X]

def fold : Projection X (foldRelation a b) :=
  projectionOfClosed _ h.equivalence (closed a b)

theorem identify (t : I) : h.fold.proj (a t) = h.fold.proj (b t) :=
  (h.fold.fibers _ _).mpr (.inr (.inl ⟨t,rfl,rfl⟩))

/-- The two initial segments have common origin and agree pointwise in
the quotient. This also covers a fold of a loop with a non-loop. -/
theorem paths : FoldPaths h.fold.proj := by
  intro x y eq
  rcases (h.fold.fibers _ _).mp eq with rfl|⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩
  · exact ⟨x,Path.refl x,Path.refl x,fun _ => rfl⟩
  · exact ⟨a 0,initial a s,(initial b s).cast h.common rfl,fun t => h.identify (min t s)⟩
  · exact ⟨a 0,(initial b s).cast h.common rfl,initial a s,fun t => (h.identify (min t s)).symm⟩

omit [CompactSpace X] [T2Space X] in
private theorem agrees (f : C(X,Y)) (same : ∀ t, f (a t) = f (b t)) :
    ∀ x y, foldRelation a b x y → f x = f y := by
  rintro x y (rfl|⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩)
  · rfl
  · exact same s
  · exact (same s).symm

def induced (f : C(X,Y)) (same : ∀ t, f (a t) = f (b t)) : C(h.fold.space,Y) :=
  h.fold.descend f (agrees f same)

theorem comm (f : C(X,Y)) (same : ∀ t, f (a t) = f (b t)) :
    (h.induced f same).comp h.fold.proj = f :=
  h.fold.descend_comp f _

theorem onto (f : C(X,Y)) (same : ∀ t, f (a t) = f (b t)) (hf : Function.Surjective f) :
    Function.Surjective (h.induced f same) := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨h.fold.proj x,DFunLike.congr_fun (h.comm f same) x⟩

end EdgePair
end Fold

section Collapse

def singleRelation (D : Set Y) (x y : Y) : Prop :=
  x = y ∨ x ∈ D ∧ y ∈ D

def componentRelation (S : Set X) (x y : X) : Prop :=
  x = y ∨ JoinedIn S x y

omit [TopologicalSpace Y] in
private theorem single_equiv (D : Set Y) : Equivalence (singleRelation D) := by
  refine ⟨fun _ => .inl rfl,?_,?_⟩
  · rintro x y (rfl|⟨hx,hy⟩)
    · exact .inl rfl
    · exact .inr ⟨hy,hx⟩
  · rintro x y z (rfl|⟨hx,hy⟩) h
    · exact h
    rcases h with rfl|⟨_,hz⟩
    · exact .inr ⟨hx,hy⟩
    · exact .inr ⟨hx,hz⟩

private theorem component_equiv (S : Set X) : Equivalence (componentRelation S) := by
  refine ⟨fun _ => .inl rfl,?_,?_⟩
  · rintro x y (rfl|h)
    · exact .inl rfl
    · exact .inr h.symm
  · rintro x y z (rfl|h) h'
    · exact h'
    rcases h' with rfl|h'
    · exact .inr h
    · exact .inr (h.trans h')

/-- Distinct path components have disjoint open neighborhoods in the
subspace. This suffices even without enumerating the components. -/
private theorem joined_closed [LocallyPathConnectedSpace X] :
    IsClosed {z : X × X | Joined z.1 z.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,y⟩ hxy
  apply Filter.mem_of_superset
    (prod_mem_nhds ((IsOpen.pathComponent x).mem_nhds (Joined.refl x))
      ((IsOpen.pathComponent y).mem_nhds (Joined.refl y)))
  rintro ⟨a,b⟩ ⟨ha,hb⟩ hab
  exact hxy ((show Joined x a from ha).trans
    ((show Joined a b from hab).trans (show Joined y b from hb).symm))

private theorem component_closed [CompactSpace X] [T2Space X]
    {S : Set X} [LocallyPathConnectedSpace S] (hs : IsClosed S) :
    IsClosed {z : X × X | componentRelation S z.1 z.2} := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  let i : S × S → X × X := fun z => (z.1.val,z.2.val)
  have cont : Continuous i :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have eq : {z : X × X | componentRelation S z.1 z.2} =
      diagonal X ∪ i '' {z : S × S | Joined z.1 z.2} := by
    ext ⟨x,y⟩
    constructor
    · rintro (he|h)
      · exact .inl he
      · exact .inr ⟨(⟨x,h.source_mem⟩,⟨y,h.target_mem⟩),h.joined_subtype,rfl⟩
    · rintro (he|⟨⟨a,b⟩,h,he⟩)
      · exact .inl he
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact .inr ((joinedIn_iff_joined a.property b.property).mpr h)
  rw [eq]
  exact isClosed_diagonal.union (joined_closed.isCompact.image cont).isClosed

variable {D : Set Y} (f : C(X,Y)) (hd : IsClosed D)

def target [CompactSpace Y] [T2Space Y] : Projection Y (singleRelation D) :=
  projectionOfClosed _ (single_equiv D) (isClosed_diagonal.union (hd.prod hd))

theorem target_collapses [CompactSpace Y] [T2Space Y] :
    Collapses (target hd).proj D :=
  ⟨(target hd).quotient.surjective,(target hd).fibers⟩

variable [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace (f ⁻¹' D : Set X)]

def source : Projection X (componentRelation (f ⁻¹' D)) :=
  projectionOfClosed _ (component_equiv _) (component_closed (hd.preimage f.continuous))

/-- Between any two identified points take a path in the preimage.
Every initial segment stays in the same component. -/
theorem source_paths : FoldPaths (source f hd).proj := by
  apply foldPaths_of_joined
  intro x y he
  rcases ((source f hd).fibers x y).mp he with rfl|h
  · exact ⟨Path.refl x,fun _ => rfl⟩
  refine ⟨h.somePath,fun t => Eq.symm (((source f hd).fibers _ _).mpr (.inr ?_))⟩
  let p := initial h.somePath.toContinuousMap t
  exact ⟨p.cast h.somePath.source.symm rfl, fun s => h.somePath_mem (min s t)⟩

variable [CompactSpace Y] [T2Space Y]

omit [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace (f ⁻¹' D : Set X)] in
private theorem collapse_factors : ∀ x y, componentRelation (f ⁻¹' D) x y →
    ((target hd).proj.comp f) x = ((target hd).proj.comp f) y := by
  rintro x y (rfl|h)
  · rfl
  · exact ((target hd).fibers _ _).mpr (.inr ⟨h.source_mem,h.target_mem⟩)

def collapsed : C((source f hd).space,(target hd).space) :=
  (source f hd).descend ((target hd).proj.comp f) (collapse_factors f hd)

theorem collapse_square :
    (target hd).proj.comp f = (collapsed f hd).comp (source f hd).proj :=
  ((source f hd).descend_comp _ (collapse_factors f hd)).symm

theorem collapse_onto (hf : Function.Surjective f) : Function.Surjective (collapsed f hd) := by
  intro y
  obtain ⟨x,rfl⟩ := ((target hd).quotient.surjective.comp hf) y
  exact ⟨(source f hd).proj x,(DFunLike.congr_fun (collapse_square f hd) x).symm⟩

end Collapse

end QuotientMoves

namespace QuotientMoves.Projection

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {R : X → X → Prop}
    (P : Projection X R) (e : P.space ≃ₜ Y)

/-- Transport the projection to a chosen homeomorphic model. -/
def transport : C(X,Y) := ⟨e ∘ P.proj,e.continuous.comp P.proj.continuous⟩

theorem transport_onto : Function.Surjective (P.transport e) :=
  e.surjective.comp P.quotient.surjective

theorem transport_fibers (x y : X) : P.transport e x = P.transport e y ↔ R x y :=
  e.injective.eq_iff.trans (P.fibers x y)

theorem transport_paths (h : FoldPaths P.proj) : FoldPaths (P.transport e) := by
  intro x y he
  obtain ⟨z,a,b,same⟩ := h x y (e.injective he)
  exact ⟨z,a,b,fun t => congrArg e (same t)⟩

end QuotientMoves.Projection

namespace Model

open QuotientMoves

private theorem carrier_compact (A : Stage.{u}) (hf : CWComplex.Finite A.carrier) :
    CompactSpace A.carrier :=
  isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact A.carrier)

/-- The marked source of n realizes the fold of the two indicated
edges, and its marked target realizes the unchanged target of m. -/
def QuotientFold (m n : Model.{u}) : Prop :=
  letI : CompactSpace m.src.carrier := carrier_compact _ m.sf
  ∃ (a b : C(I,m.src.carrier)) (h : EdgePair a b)
    (same : ∀ t, m.f (a t) = m.f (b t))
    (e : h.fold.space ≃ₜ n.src.carrier) (r : n.tgt.carrier ≃ₜ m.tgt.carrier),
    ∀ x, h.induced m.f same x = r (n.f (e x))

theorem QuotientFold.toFold {m n : Model.{u}} (w : QuotientFold m n) : Fold m n := by
  letI : CompactSpace m.src.carrier := carrier_compact _ m.sf
  obtain ⟨a,b,h,same,e,r,comm⟩ := w
  refine ⟨h.fold.transport e,⟨r,r.continuous⟩,h.fold.transport_onto e,
    h.fold.transport_paths e h.paths,?_⟩
  exact ContinuousMap.ext fun x =>
    (DFunLike.congr_fun (h.comm m.f same) x).symm.trans (comm (h.fold.proj x))

/-- The local connectivity needed for a component collapse follows
when the preimage is a subcomplex of the source. -/
theorem preimage_local (m : Model.{u}) (D : Set m.tgt.carrier)
    (sub : letI := m.src.internal
           ∃ T : CWComplex.Subcomplex (Set.univ : Set m.src.carrier),
             (T : Set m.src.carrier) = m.f ⁻¹' D) :
    LocallyPathConnectedSpace (m.f ⁻¹' D : Set m.src.carrier) := by
  letI := m.src.internal
  obtain ⟨T,eq⟩ := sub
  rw [← eq]
  exact (subspaceStage (E := m.src.carrier) m.src.dim T).localPathConnected

/-- The selected model is a reparametrization of the induced map
between the two quotient spaces. The preimage may be disconnected. -/
def ComponentModel (m n : Model.{u}) {D : Set m.tgt.carrier} (hd : IsClosed D) : Prop :=
  letI : CompactSpace m.src.carrier := carrier_compact _ m.sf
  letI : CompactSpace m.tgt.carrier := carrier_compact _ m.tf
  ∃ pc : LocallyPathConnectedSpace (m.f ⁻¹' D : Set m.src.carrier),
    letI := pc
    ∃ (e : (source m.f hd).space ≃ₜ n.src.carrier)
      (r : (QuotientMoves.target hd).space ≃ₜ n.tgt.carrier),
      ∀ x, r (collapsed m.f hd x) = n.f (e x)

theorem ComponentModel.square {m n : Model.{u}} {D : Set m.tgt.carrier}
    {hd : IsClosed D} (w : ComponentModel m n hd) :
    ∃ (p : C(m.src.carrier,n.src.carrier)) (q : C(m.tgt.carrier,n.tgt.carrier)),
      Function.Surjective p ∧ FoldPaths p ∧ Collapses q D ∧ q.comp m.f = n.f.comp p := by
  letI : CompactSpace m.src.carrier := carrier_compact _ m.sf
  letI : CompactSpace m.tgt.carrier := carrier_compact _ m.tf
  obtain ⟨pc,e,r,comm⟩ := w
  letI : LocallyPathConnectedSpace (m.f ⁻¹' D : Set m.src.carrier) := pc
  refine ⟨(source m.f hd).transport e,(QuotientMoves.target hd).transport r,
    (source m.f hd).transport_onto e,(source m.f hd).transport_paths e (source_paths m.f hd),
    ⟨(QuotientMoves.target hd).transport_onto r,(QuotientMoves.target hd).transport_fibers r⟩,?_⟩
  apply ContinuousMap.ext
  intro x
  exact (congrArg r (DFunLike.congr_fun (collapse_square m.f hd) x)).trans
    (comm ((source m.f hd).proj x))

/-- Once a balanced subcomplex is contractible, the geometric input
remaining here is a marked CW realization of the component quotient
with the specified counts. -/
def QuotientCollapse (mark : Model.{u} → Prop) (m : Model.{u})
    {F L : Type} (r : F → FreeGroup L) (s : Profile) : Prop :=
  letI := m.tgt.internal
  ∃ D : CWComplex.Subcomplex (Set.univ : Set m.tgt.carrier),
    Rose.Realized (subspaceStage (E := m.tgt.carrier) m.tgt.dim D) r ∧
      (ContractibleSpace (D : Set m.tgt.carrier) →
        ∃ n : Model.{u}, mark n ∧ n.height ≤ m.height ∧ n.complexity = s ∧
          ComponentModel m n D.closed)

theorem QuotientCollapse.toCollapse {mark : Model.{u} → Prop} {m : Model.{u}}
    {F L : Type} {r : F → FreeGroup L} {s : Profile}
    (w : QuotientCollapse mark m r s) : Collapse mark m r s := by
  letI := m.tgt.internal
  obtain ⟨D,real,create⟩ := w
  refine ⟨m.tgt.internal,finite_internal _ m.tf,m.tgt.dim,D,real,?_⟩
  intro hc
  obtain ⟨n,marked,le,eq,model⟩ := create hc
  obtain ⟨p,q,sq⟩ := model.square
  exact ⟨n,p,q,marked,le,eq,sq⟩

end Model

end
end WhiteheadDirect
