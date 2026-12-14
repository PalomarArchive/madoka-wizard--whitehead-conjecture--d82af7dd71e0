module

public import WhiteheadDirect.SimplicialMap
public import WhiteheadDirect.RimGridData
public import WhiteheadDirect.ConseqCells

/-!
# A simplicial mapping cylinder capped by a cone

Give each attaching circle its own inner ring and central vertex.
The outer vertices may repeat, including along constant intervals.
On those intervals the outer triangle degenerates to an edge.
-/
@[expose] public section

open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
noncomputable section
namespace WhiteheadDirect
universe u

variable {K L F : Type u} {D : Simplices K L}

structure CapPlan (D : Simplices K L) (F : Type u) where
  n : F → ℕ
  grid : ∀ j, RimGrid (n j)
  p : ∀ j, Fin (n j) → K
  edge : ∀ j i, ∃ l, p j i ∈ D.face l ∧ p j ((grid j).next i) ∈ D.face l

namespace CapPlan
variable (P : CapPlan D F)

abbrev Keys := Σ j : F, Fin (P.n j)
abbrev Vertex := K ⊕ (F ⊕ P.Keys)
abbrev Tiles := L ⊕ (P.Keys × Fin 3)

def old (i : K) : P.Vertex := .inl i
def center (j : F) : P.Vertex := .inr (.inl j)
def ring (j : F) (i : Fin (P.n j)) : P.Vertex := .inr (.inr ⟨j,i⟩)

def oldEmb : K ↪ P.Vertex := ⟨P.old,Sum.inl_injective⟩

def tile (j : F) (i : Fin (P.n j)) : Fin 3 → Finset P.Vertex
  | 0 => {P.center j,P.ring j i,P.ring j ((P.grid j).next i)}
  | 1 => {P.old (P.p j i),P.ring j i,P.ring j ((P.grid j).next i)}
  | 2 => {P.old (P.p j i),P.old (P.p j ((P.grid j).next i)),P.ring j ((P.grid j).next i)}

def shape : Simplices P.Vertex P.Tiles where
  face := Sum.elim (fun l => (D.face l).map P.oldEmb) (fun t => P.tile t.1.1 t.1.2 t.2)
  small := by
    rintro (l|⟨⟨j,i⟩,s⟩)
    · simpa only [Sum.elim_inl,Finset.card_map] using D.small l
    have le (a b c : P.Vertex) : ({a,b,c} : Finset _).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    fin_cases s <;> apply le
  cover := by
    rintro (i|j|⟨j,i⟩)
    · obtain ⟨l,h⟩ := D.cover i
      exact ⟨.inl l,Finset.mem_map.mpr ⟨i,h,rfl⟩⟩
    · let y : Period.S := ⟨1,by simp [Period.S]⟩
      obtain ⟨i,_,_⟩ := (P.grid j).onto y
      exact ⟨.inr (⟨j,i⟩,0),Finset.mem_insert_self _ _⟩
    · exact ⟨.inr (⟨j,i⟩,0),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

def base : D.Inclusion P.shape where
  vertex := P.old
  inj := P.oldEmb.injective
  faces l := ⟨.inl l,fun i hi => Finset.mem_map.mpr ⟨i,hi,rfl⟩⟩

@[simp] theorem center_ne_ring (j k : F) (i : Fin (P.n k)) : P.center j ≠ P.ring k i :=
  fun h => by cases h

@[simp] theorem ring_inj (j : F) (i k : Fin (P.n j)) : P.ring j i = P.ring j k ↔ i = k := by
  simp [ring]

end CapPlan
end WhiteheadDirect
