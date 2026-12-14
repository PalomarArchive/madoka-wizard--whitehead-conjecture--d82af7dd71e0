import WhiteheadDirect.Potentials
import WhiteheadDirect.CellEuler
import WhiteheadDirect.ConseqTest
/-!
Geometric witnesses for changes of a marked map. We distinguish
homotopy equivalences on the source (pivot, parallel edges, cancellation)
from quotients with the path condition (folds, balanced collapses).
No new map is required to be essential or to have positive Euler
characteristic. Both facts will be deduced for every competitor used.
-/
open Topology CyclicTowers.Topology CyclicTowers.Counting CyclicTowers.Presentation
open scoped unitInterval
open Finset
namespace WhiteheadDirect
universe u

/-- A homotopy retract inherits absence of an infinite cyclic quotient.
The lift descends along a homotopy section using covering homotopy. -/
theorem retract_no_cyclic {A B : Stage.{u}} (q : C(A.carrier,B.carrier))
    (s : C(B.carrier,A.carrier)) (right : (q.comp s).Homotopic (ContinuousMap.id _))
    (hc : ConnectedSpace A.carrier) (hc' : ConnectedSpace B.carrier) (x : A.carrier)
    (none : ¬ MapsOntoZ (FundamentalGroup A.carrier x)) :
    ¬ MapsOntoZ (FundamentalGroup B.carrier (q x)) := by
  letI : LocallyPathConnectedSpace A.carrier := A.localPathConnected
  letI : PathConnectedSpace A.carrier := .of_locallyPathConnectedSpace
  rintro ⟨χ,hχ⟩
  obtain ⟨E,t,p,hp,e,he,hker⟩ := topologicalCovers B (q x) χ hχ
  have hr : (FundamentalGroup.map q x).range ≤ (FundamentalGroup.mapOfEq p he).range := by
    rw [← hker]
    rintro _ ⟨w,rfl⟩
    exact character_trivial none (χ.comp (FundamentalGroup.map q x)) w
  obtain ⟨g,⟨-,hg⟩,-⟩ := hp.1.existsUnique_continuousMap_lifts_of_range_le (f := q) he hr
  obtain ⟨H⟩ := right
  have h0 : ∀ b, H (0,b) = p ((g.comp s) b) :=
    fun b => (H.apply_zero b).trans (congrFun hg (s b)).symm
  let K := hp.1.liftHomotopy H (g.comp s) h0
  let j : C(B.carrier,E) := ⟨fun b => K (1,b),K.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  have lifts : p ∘ K = (H : C(I × B.carrier,B.carrier)) :=
    hp.1.liftHomotopy_lifts H.toContinuousMap (g.comp s) h0
  exact hp.no_section j fun b => (congrFun lifts (1,b)).trans (H.apply_one b)

namespace Model

/-- The extra predicate specifies which data encode genuine marked
polygonal maps. The counting argument is uniform in this predicate. -/
def bad (mark : Model.{u} → Prop) : Set Model.{u} :=
  {m | mark m ∧ m.NoZ ∧ m.Essential}

def competition (mark : Model.{u} → Prop) (m : Model.{u}) : Set Profile :=
  complexity '' {n ∈ bad mark | n.height ≤ m.height}

/-- Projection after an elementary homotopy equivalence of the source.
The target can also be restricted, so no inverse is requested there. -/
def Projects (m n : Model.{u}) : Prop :=
  ∃ (e : ContinuousMap.HomotopyEquiv n.src.carrier m.src.carrier)
    (r : C(n.tgt.carrier,m.tgt.carrier)), (m.f.comp e.toFun).Homotopic (r.comp n.f)

theorem Projects.pass {m n : Model.{u}} (h : Projects m n)
    (z : m.NoZ) (ess : m.Essential) : n.NoZ ∧ n.Essential := by
  obtain ⟨e,r,comm⟩ := h
  obtain ⟨x,hx⟩ := z
  exact ⟨⟨_,retract_no_cyclic (A:=m.src) (B:=n.src) e.invFun e.toFun e.left_inv
    m.sc n.sc x hx⟩,essential_of_projection e r comm ess⟩

/-- For an edge fold we only require a square, a surjection on points
and a pair of paths above each identification. -/
def Fold (m n : Model.{u}) : Prop :=
  ∃ (p : C(m.src.carrier,n.src.carrier)) (r : C(n.tgt.carrier,m.tgt.carrier)),
    Function.Surjective p ∧ FoldPaths p ∧ m.f = r.comp (n.f.comp p)

theorem Fold.pass {m n : Model.{u}} (h : Fold m n)
    (z : m.NoZ) (ess : m.Essential) : n.NoZ ∧ n.Essential := by
  obtain ⟨p,r,sur,path,comm⟩ := h
  exact ⟨noZ_quotient p sur path z, essential_of_factor p r
    (by rw [comm]) ess⟩

/-- First read the actual subcomplex. Only after it has been proved
contractible must the construction produce a new admissible target. -/
def Collapse (mark : Model.{u} → Prop) (m : Model.{u})
    {F L : Type} (r : F → FreeGroup L) (profile' : Profile) : Prop :=
  ∃ c : CWComplex (Set.univ : Set m.tgt.carrier), letI := c
  ∃ (_ : CWComplex.Finite (Set.univ : Set m.tgt.carrier))
    (hd : DimLETwo (Set.univ : Set m.tgt.carrier))
    (D : CWComplex.Subcomplex (Set.univ : Set m.tgt.carrier)),
    Rose.Realized (subspaceStage (E:=m.tgt.carrier) hd D) r ∧
    (ContractibleSpace (D : Set m.tgt.carrier) →
    ∃ (n : Model.{u}) (p : C(m.src.carrier,n.src.carrier)) (q : C(m.tgt.carrier,n.tgt.carrier)),
      mark n ∧ n.height ≤ m.height ∧ n.complexity = profile' ∧
      Function.Surjective p ∧ FoldPaths p ∧ Collapses q D ∧ q.comp m.f = n.f.comp p)

theorem Collapse.pass {mark : Model.{u} → Prop} {m : Model.{u}} {F L : Type}
    {r : F → FreeGroup L} {s : Profile} (h : Collapse mark m r s)
    (triv : Subsingleton (Old r)) (bij : Function.Bijective (boundary ℤ r))
    (z : m.NoZ) (ess : m.Essential) : s ∈ competition mark m := by
  obtain ⟨c,fin,hd,D,rd,create⟩ := h
  letI := c
  letI := fin
  have hc : ContractibleSpace (D : Set m.tgt.carrier) := rd.contractible_of_trivial triv bij
  obtain ⟨n,p,q,hn,le,prof,sur,path,sq,comm⟩ := create hc
  exact ⟨n,⟨⟨hn,noZ_quotient p sur path z,essential_of_collapse D p q sq comm hc ess⟩,le⟩,prof⟩

/-- The three shape-preserving changes of §§2 and 4 for a locally folded
map. Each specifies a new marked model, its incidence profile and a
geometric diagram. The matching condition, shortened words and exact
number of mixed edges are supplied by the proof. -/
structure GraphMoves (mark : Model.{u} → Prop) (m : Model.{u}) (Y : Presented.{u} m.X) : Prop where
  collapse : ∀ (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters)),
    F.Nonempty → Supported m.X F L → F.card = L.card →
    ∀ r : F → FreeGroup L, Compatible m.X Y.words F L r →
    (∀ j, j ∉ F → Deletion.shorten m.X L (Y.words j) ≠ []) →
    Collapse mark m r (deleteProfile m.X F L)
  pivot : ∀ i H, i ∈ H → m.X.opp i ∉ H → Matching m.X i H →
    ∃ n : Model.{u}, mark n ∧ n.height ≤ m.height ∧ n.complexity = moveProfile m.X H i ∧
      Projects m n
  split : ∀ i H, H ⊆ m.X.occ (m.X.letter i) → H.Nonempty →
    (m.X.occ (m.X.letter i) \ H).Nonempty →
    ∃ n : Model.{u}, mark n ∧ n.height ≤ max m.height (mixedEdges m.X i H).card ∧
      n.complexity = splitProfile m.X (m.X.letter i) H (mixedEdges m.X i H).card ∧
      Projects m n

/-- Either a spanning-tree presentation or integration of closed weights
on the source suffices. -/
def SourceReading (m : Model) : Prop := TreePresentation m.src ∨ m.Integrates

theorem SourceReading.positive {m : Model} (read : SourceReading m) (z : m.NoZ) :
    Fintype.card (Fin m.edges) < Fintype.card (Fin m.vertices) + ∑ j, m.X.k j :=
  read.elim (m.euler z) (m.euler_integrates z)

/-- The direct argument after elementary reductions. In particular
the split is permitted to increase the maximum multiplicity. -/
theorem graph_contradiction {mark : Model.{u} → Prop} {m : Model.{u}}
    (coef : Coefficients) (Y : Presented.{u} m.X)
    (z : m.NoZ) (ess : m.Essential)
    (small : Minimal m.height (competition mark m) m.complexity)
    (loc : m.X.LocallyInjective) (turns : m.X.Turns) (moves : GraphMoves mark m Y) :
    False := by
  have nb : m.X.NoBalanced := by
    apply no_balanced m.X m.W m.pos m.bound small
    intro F L ne hs eq
    obtain ⟨r,compat,triv,bij⟩ := Y.balanced coef F L ne hs eq
    exact (moves.collapse F L ne hs eq r compat
      (Y.shortened_nonempty coef F L ne hs eq)).pass triv bij z ess
  have cut : m.X.NoReducingPartition m.height := by
    apply no_partition m.X small
    intro i H hi ho
    obtain ⟨n,hn,le,prof,sq⟩ := moves.pivot i H hi ho
      (matching m.X m.disks.consistent loc hi ho)
    exact ⟨n,⟨⟨hn,sq.pass z ess⟩,le⟩,prof⟩
  have split : m.X.NoImprovingSplit m.height := by
    apply no_split m.X small
    intro i H sub early late le
    obtain ⟨n,hn,he,prof,sq⟩ := moves.split i H sub early late
    rw [mixed_card m.X m.disks.consistent i H,max_eq_left le] at he
    rw [mixed_card m.X m.disks.consistent i H] at prof
    exact ⟨n,⟨⟨hn,sq.pass z ess⟩,he⟩,prof⟩
  exact m.X.counting_contradiction m.W m.back turns loc m.bound nb cut split (m.euler_unconditional z)

end Model
end WhiteheadDirect
