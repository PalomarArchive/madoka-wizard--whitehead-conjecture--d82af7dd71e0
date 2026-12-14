module

public import WhiteheadDirect.GraphSpaceData
public import WhiteheadDirect.WordRoseData
public import WhiteheadDirect.WordCycle
public import WhiteheadDirect.RimSlide

/-!
# Polygon data before finite numbering

The geometry uses arbitrary finite index types. Source disks have a
separate index K so a new family of disks can be distinguished from
the original ones without transporting their characteristic maps.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

variable {V E L J R K : Type}

structure Plan (V E L J R K : Type) where
  vertex : E × Bool → V
  label : E × Bool → L × Bool
  start : R → L × Bool
  ends : R → ℕ → E × Bool
  owner : R → J
  k : J → ℕ
  face : (Σ j, Fin (k j)) ≃ K
  w : J → List R
  cycle : WordCycle w owner
  nodup : ∀ j, (w j).Nodup
  pos : ∀ j, 0 < k j
  consistent : ∀ e b, label (e,!b) = ((label (e,b)).1,!(label (e,b)).2)
  reads : ∀ p t, t < k (owner p) → label (ends p t) = start p
  joins : ∀ p t, t < k (owner p) →
    vertex (reverseEnd (ends p t)) = vertex (ends (cycle.next p) t)
  onto : Function.Surjective (fun e => (label (e,true)).1)

namespace Plan
variable (W : Plan V E L J R K)

def word (j : J) := (W.w j).map W.start

def walk (G : GraphSpace.{u} V E W.vertex) (a : E × Bool) (t : I) :=
  G.path a.1 (if a.2 then t else unitInterval.symm t)

structure Space where
  G : GraphSpace.{u} V E W.vertex
  r : K → C(Period.S,G.space)
  A : G.Attached r
  B : WordRose.{u} J L W.word
  f : C(A.stage.carrier,B.stage.carrier)
  onto : Function.Surjective f
  edge : ∀ a t, f (A.base (W.walk G a t)).val =
    (B.b.edge (W.label a).1 (if (W.label a).2 then t else unitInterval.symm t)).val
  disk : ∀ j z, f (A.disks.chart (W.face j) z) = B.disks.chart j.1 z
  bottom : ∀ j (k : Fin (W.k j)) p u v, W.w j = u ++ p :: v → ∀ t s : I,
    (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    A.disks.chart (W.face ⟨j,k⟩) (Rose.square s 0) = (A.base (W.walk G (W.ends p k.val) t)).val
  sides : ∀ i s t, s = 0 ∨ s = 1 ∨ t = 1 →
    A.disks.chart i (Rose.square s t) = A.disks.chart i (Rose.square 0 0)

end Plan
end WhiteheadDirect
