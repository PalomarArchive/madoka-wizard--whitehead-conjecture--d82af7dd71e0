import WhiteheadDirect.Model
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The strict Euler bound without a tree presentation

Count incidences of actual signed edge ends in the numbered source disks.
Closed integral edge weights are differences of potentials if they extend
to homotopy-invariant additive path weights and the source has no infinite
cyclic quotient. Clear denominators before applying rank-nullity over ℚ.
-/

open Topology CyclicTowers.Topology Finset
namespace WhiteheadDirect

noncomputable section
universe u

namespace Model
variable (m : Model.{u})

abbrev DiskIndex := (j : Fin m.faces) × Fin (m.X.k j)

/-- Every occurrence on a disk contributes the signed weight of its edge.
The same edge may contribute more than once. -/
def faceSum {R : Type} [AddCommGroup R] (w : Fin m.edges → R)
    (j : Fin m.faces) (t : Fin (m.X.k j)) : R :=
  ∑ p ∈ univ.filter (fun p => m.X.owner p = j),
    let e := m.disks.endAt p t.val
    if e.2 then w e.1 else -w e.1

def ClosedWeights (w : Fin m.edges → ℤ) : Prop :=
  ∀ j (t : Fin (m.X.k j)), m.faceSum w j t = 0

def Potentials : Prop :=
  ∀ w, m.ClosedWeights w → ∃ f : Fin m.vertices → ℤ,
    ∀ e, w e = f (m.X.vertex (e,false)) - f (m.X.vertex (e,true))

/-- The source is nonempty. The numbering rules force it to have at
least one vertex, even if it is presented with no edges or faces. -/
theorem has_vertex : Nonempty (Fin m.vertices) := by
  obtain ⟨x⟩ := m.sc.toNonempty
  have he : (⋃ n, ⋃ i : RelCWComplex.cell m.src.carrier n,
      RelCWComplex.closedCell n i) = m.src.carrier := CWComplex.union
  have hx : x.val ∈ ⋃ n, ⋃ i : RelCWComplex.cell m.src.carrier n,
      RelCWComplex.closedCell n i := by rw [he]; exact x.property
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i,_⟩ := Set.mem_iUnion.mp hn
  have hp := (Nat.card_pos_iff (α := RelCWComplex.cell m.src.carrier n)).mpr
    ⟨⟨i⟩,m.sf.finite_cell n⟩
  match n with
  | 0 =>
    rw [m.vc] at hp
    exact ⟨⟨0,hp⟩⟩
  | 1 =>
    rw [m.ec] at hp
    exact ⟨m.X.vertex (⟨0,hp⟩,true)⟩
  | 2 =>
    rw [m.fc] at hp
    obtain ⟨j,_,_⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    obtain ⟨p,_⟩ := m.W.nonempty j
    exact ⟨m.X.vertex (m.disks.endAt p 0)⟩
  | k+3 => exact ((m.src.dim _ (by omega)).false i).elim

def coboundary : (Fin m.edges → ℚ) →ₗ[ℚ] (m.DiskIndex → ℚ) where
  toFun w a := m.faceSum w a.1 a.2
  map_add' x y := by
    funext a
    simp only [faceSum,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split <;> simp [add_comm]
  map_smul' c w := by
    funext a
    simp only [faceSum,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro p _
    split <;> simp

def gradient : (Fin m.vertices → ℚ) →ₗ[ℚ] (Fin m.edges → ℚ) where
  toFun f e := f (m.X.vertex (e,false)) - f (m.X.vertex (e,true))
  map_add' f g := by funext e; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext e; simp [mul_sub]

private theorem clear_denominators {E : Type} [Fintype E] (x : E → ℚ) :
    ∃ (d : ℚ) (w : E → ℤ), d ≠ 0 ∧ (fun e => (w e : ℚ)) = d • x := by
  let D := ∏ e, (x e).den
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun e _ => (x e).den_ne_zero)
  have hd : ∀ e, (x e).den ∣ D := fun e => dvd_prod_of_mem _ (mem_univ e)
  choose k hk using hd
  refine ⟨D,fun e => (k e : ℤ) * (x e).num, Nat.cast_ne_zero.mpr hD, ?_⟩
  funext e
  rw [Pi.smul_apply,smul_eq_mul,hk e,Nat.cast_mul,mul_comm (↑(x e).den : ℚ),mul_assoc,
    Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]

theorem cast_faceSum (w : Fin m.edges → ℤ) (j : Fin m.faces) (t : Fin (m.X.k j)) :
    ((m.faceSum w j t : ℤ) : ℚ) = m.faceSum (fun e => (w e : ℚ)) j t := by
  unfold faceSum
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro p _
  dsimp only
  split <;> simp

theorem ker_le_gradient (h : m.Potentials) :
    m.coboundary.ker ≤ m.gradient.range := by
  intro x hx
  obtain ⟨d,w,hd,hw⟩ := clear_denominators x
  have hc : m.ClosedWeights w := by
    intro j t
    apply Int.cast_injective (α := ℚ)
    rw [m.cast_faceSum,Int.cast_zero,hw]
    change (m.coboundary (d • x)) ⟨j,t⟩ = 0
    rw [map_smul,LinearMap.mem_ker.mp hx,smul_zero]
    rfl
  obtain ⟨f,hf⟩ := h w hc
  have he : m.gradient (fun v => (f v : ℚ)) = d • x := by
    rw [← hw]
    funext e
    rw [hf,Int.cast_sub]
    rfl
  exact ⟨d⁻¹ • (fun v => (f v : ℚ)),by rw [map_smul,he,inv_smul_smul₀ hd]⟩

theorem euler_potentials (h : m.Potentials) :
    Fintype.card (Fin m.edges) < Fintype.card (Fin m.vertices) + ∑ j, m.X.k j := by
  obtain ⟨v⟩ := m.has_vertex
  have ht : m.gradient.ker ≠ ⊥ := by
    intro he
    have hc : (fun _ : Fin m.vertices => (1 : ℚ)) ∈ m.gradient.ker := by
      apply LinearMap.mem_ker.mpr
      funext e
      exact sub_self _
    rw [he,Submodule.mem_bot] at hc
    exact one_ne_zero (congrFun hc v)
  have hp : 0 < Module.finrank ℚ m.gradient.ker :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ht)
  have hg := m.gradient.finrank_range_add_finrank_ker
  have he := m.coboundary.finrank_range_add_finrank_ker
  have hi := Submodule.finrank_mono (m.ker_le_gradient h)
  have hf := m.coboundary.range.finrank_le
  rw [Module.finrank_pi] at hg he hf
  simp only [DiskIndex,Fintype.card_sigma,Fintype.card_fin] at hf hg he ⊢
  omega

end Model

section PathIntegrals
open CharacterCover

variable {X : Type*} [TopologicalSpace X] (W : Weight X) (x : X)

private def pathIntegral {a b : X} : Path.Homotopic.Quotient a b → ℤ :=
  Quotient.lift (fun p : Path a b => W.val p) (fun _ _ h => W.hom h)

private theorem integral_add {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) :
    pathIntegral W (p.trans q) = pathIntegral W p + pathIntegral W q := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      rw [← Path.Homotopic.Quotient.mk_trans]
      exact W.add p q

/-- Restriction to loops gives a character of the actual fundamental group.
Multiplication of endomorphisms reverses the order of path concatenation. -/
def loopCharacter : FundamentalGroup X x →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (pathIntegral W g.toPath)
  map_one' := congrArg Multiplicative.ofAdd (W.zero x)
  map_mul' g h := by
    change Multiplicative.ofAdd (pathIntegral W (h.toPath.trans g.toPath)) = _
    rw [integral_add,add_comm]
    rfl

theorem integral_zero (n : ¬ MapsOntoZ (FundamentalGroup X x)) (p : Path x x) :
    W.val p = 0 := by
  have h := character_trivial n (loopCharacter W x) (FundamentalGroup.fromPath (.mk p))
  exact congrArg Multiplicative.toAdd h

/-- Choose one path from the basepoint to each point. Two choices give the
same integral because the resulting loop has zero weight. -/
theorem path_potential [PathConnectedSpace X] (n : ¬ MapsOntoZ (FundamentalGroup X x)) :
    ∃ f : X → ℤ, ∀ {a b : X}, ∀ p : Path a b, W.val p = f b - f a := by
  let u := PathConnectedSpace.somePath x
  refine ⟨fun y => W.val (u y),?_⟩
  intro a b p
  have hs := integral_zero W x n ((u b).trans (u b).symm)
  have ht := integral_zero W x n (((u a).trans p).trans (u b).symm)
  rw [W.add] at hs
  rw [W.add,W.add] at ht
  change W.val p = W.val (u b) - W.val (u a)
  omega

end PathIntegrals

namespace Model
variable (m : Model.{u})

/-- The realization condition on a marking. The paths are fixed before
choosing a cocycle. Only the extension to paths is required, without any
assertion about its periods or an Euler characteristic bound. -/
def Integrates : Prop :=
  ∃ (v : Fin m.vertices → m.src.carrier)
    (p : ∀ e : Fin m.edges, Path (v (m.X.vertex (e,true))) (v (m.X.vertex (e,false)))),
    ∀ w, m.ClosedWeights w → ∃ W : CharacterCover.Weight m.src.carrier,
      ∀ e, W.val (p e) = w e

theorem potentials_of_integrates (z : m.NoZ) (h : m.Integrates) : m.Potentials := by
  letI : ConnectedSpace m.src.carrier := m.sc
  letI : LocallyPathConnectedSpace m.src.carrier := m.src.localPathConnected
  letI : PathConnectedSpace m.src.carrier := .of_locallyPathConnectedSpace
  obtain ⟨x,n⟩ := z
  obtain ⟨v,p,ext⟩ := h
  intro w hw
  obtain ⟨W,hW⟩ := ext w hw
  obtain ⟨f,hf⟩ := path_potential W x n
  exact ⟨f ∘ v,fun e => (hW e).symm.trans (hf (p e))⟩

theorem euler_integrates (z : m.NoZ) (h : m.Integrates) :
    Fintype.card (Fin m.edges) < Fintype.card (Fin m.vertices) + ∑ j, m.X.k j :=
  m.euler_potentials (m.potentials_of_integrates z h)

end Model
end
end WhiteheadDirect
