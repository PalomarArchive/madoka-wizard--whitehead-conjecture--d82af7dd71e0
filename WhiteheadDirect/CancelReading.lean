import WhiteheadDirect.Polygon
import WhiteheadDirect.Pivot
import WhiteheadDirect.WordCycle

/-!
# Reading a cancellation, including the cyclic seam

A word changes only in the face containing the specified position.
Deleting adjacent inverse letters from the interior preserves the
element of the free group. Across the seam it conjugates that element.
The ambient presentation therefore remains available. Injectivity of
its rational boundary rules out an empty shortened word.
-/
open CyclicTowers.Counting CyclicTowers.Presentation
namespace WhiteheadDirect
universe u

namespace WordCycle
variable {J R : Type} [DecidableEq R] {w : J → List R} {owner : R → J}

private theorem keep_rest {p q : R} {l : List R} (hp : p ∉ l) (hq : q ∉ l) :
    l.filter (fun t => decide (t ∉ ({p,q} : Finset R))) = l := by
  apply List.filter_eq_self.mpr
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton,decide_eq_true_eq]
  exact fun h => h.elim (fun e => hp (e ▸ ht)) (fun e => hq (e ▸ ht))

/-- The order of multiplication is opposite the order of traversal.
These cases also specify the exact list left after erasure, before
any word reduction or change of numbering. -/
theorem erase_cases (C : WordCycle w owner) (hn : ∀ j, (w j).Nodup)
    (p : R) (ne : C.next p ≠ p) (j : J) :
    let l := (w j).filter (fun t => decide (t ∉ ({p,C.next p} : Finset R)))
    (owner p ≠ j ∧ l = w j) ∨
    (∃ x y, w j = x ++ C.next p :: p :: y ∧ l = x ++ y) ∨
    (∃ x, w j = p :: x ++ [C.next p] ∧ l = x) := by
  by_cases ho : owner p = j
  · have hd := hn j
    rcases C.step j p ho with ⟨x,y,h⟩|⟨x,h⟩|⟨_,eq⟩
    · refine .inr (.inl ⟨x,y,h,?_⟩)
      rw [h] at hd
      obtain ⟨_,hr,dis⟩ := List.nodup_append.mp hd
      have hp : p ∉ x := fun hx => dis p hx p (by simp) rfl
      have hq : C.next p ∉ x := fun hx => dis _ hx _ List.mem_cons_self rfl
      have hr' := List.nodup_cons.mp hr
      have kp := hr'.2.notMem
      have kq : C.next p ∉ y := fun hy => hr'.1 (List.mem_cons_of_mem _ hy)
      rw [h,List.filter_append,keep_rest hp hq]
      simp only [List.filter_cons,Finset.mem_insert,Finset.mem_singleton,or_true,true_or,
        not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        congrArg (x ++ ·) (keep_rest kp kq)
    · refine .inr (.inr ⟨x,h,?_⟩)
      rw [h,List.cons_append] at hd
      obtain ⟨hs,ht⟩ := List.nodup_cons.mp hd
      have hp : p ∉ x := fun hx => hs (List.mem_append.mpr (.inl hx))
      have hq : C.next p ∉ x := fun hx =>
        (List.nodup_append.mp ht).2.2 _ hx _ List.mem_cons_self rfl
      rw [h,List.cons_append,List.filter_cons,List.filter_append,keep_rest hp hq]
      simp
    · exact (ne eq).elim
  · exact .inl ⟨ho,keep_rest (fun h => ho ((C.mem j p).mp h))
      (fun h => ho ((C.same p).symm.trans ((C.mem j _).mp h)))⟩

end WordCycle

theorem Ambient.relator_ne_one {J B : Type} {r : J → FreeGroup B}
    (amb : Ambient.{u} r) (j : J) : r j ≠ 1 := by
  classical
  intro he
  have hz : (Finsupp.single j (1 : ℚ)) = 0 := by
    apply amb.inj
    simp [boundary,he]
  have := DFunLike.congr_fun hz j
  simp at this

namespace Model

def erasePair (m : Model) (p q : Fin m.positions) : Bool :=
  decide (q ∉ ({p,m.W.next p} : Finset _))

theorem inverse_next_ne (m : Model) (p : Fin m.positions)
    (inv : m.W.start (m.W.next p) = m.X.opp (m.W.start p)) : m.W.next p ≠ p :=
  fun eq => opposite_ne m.X _ (inv.symm.trans (congrArg m.W.start eq))

namespace Polygon
variable {m : Model.{u}} (P : Polygon m)

theorem cancel_cases (p : Fin m.positions)
    (inv : m.W.start (m.W.next p) = m.X.opp (m.W.start p)) (j : Fin m.faces) :
    (m.X.owner p ≠ j ∧ (P.tgt.positions j).filter (m.erasePair p) = P.tgt.positions j) ∨
    (∃ x y, P.tgt.positions j = x ++ m.W.next p :: p :: y ∧
      (P.tgt.positions j).filter (m.erasePair p) = x ++ y) ∨
    (∃ x, P.tgt.positions j = p :: x ++ [m.W.next p] ∧
      (P.tgt.positions j).filter (m.erasePair p) = x) := by
  let C : WordCycle P.tgt.positions m.X.owner :=
    ⟨m.W.next,P.tgt.owner,m.W.nonempty,m.W.same,m.W.cyclic,P.order⟩
  exact C.erase_cases P.tgt.unique p (m.inverse_next_ne p inv) j

private theorem signed_opp (m : Model) (i : Fin m.dirs) :
    WhiteheadDirect.signed m.X (m.X.opp i) = (WhiteheadDirect.signed m.X i)⁻¹ := by
  simp only [WhiteheadDirect.signed,Diagram.opp,Diagram.letter,Equiv.apply_symm_apply]
  cases (m.X.direction i).2 <;> simp

theorem cancel_conj (p : Fin m.positions)
    (inv : m.W.start (m.W.next p) = m.X.opp (m.W.start p)) (j : Fin m.faces) :
    IsConj (readWord m.X ((P.tgt.positions j).map m.W.start))
      (readWord m.X (((P.tgt.positions j).filter (m.erasePair p)).map m.W.start)) := by
  rcases P.cancel_cases p inv j with ⟨_,eq⟩|⟨x,y,old,new⟩|⟨x,old,new⟩
  · rw [eq]
  · rw [new,old]
    simp only [readWord,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
      inv,signed_opp,inv_mul_cancel_left]
    exact IsConj.refl _
  · rw [new,old]
    apply IsConj.symm
    refine isConj_iff.mpr ⟨WhiteheadDirect.signed m.X (m.W.start p),?_⟩
    simp [readWord,inv,signed_opp,mul_assoc]

theorem cancel_ambient (p : Fin m.positions)
    (inv : m.W.start (m.W.next p) = m.X.opp (m.W.start p)) :
    Ambient.{u} (fun j => readWord m.X (((P.tgt.positions j).filter (m.erasePair p)).map m.W.start)) :=
  P.tgt.ambient.change_basis_conj (MulEquiv.refl _) (P.cancel_conj p inv)

theorem cancel_ne (p : Fin m.positions)
    (inv : m.W.start (m.W.next p) = m.X.opp (m.W.start p)) (j : Fin m.faces) :
    (P.tgt.positions j).filter (m.erasePair p) ≠ [] := by
  intro eq
  apply (P.cancel_ambient p inv).relator_ne_one j
  simp [eq,readWord]

end Polygon
end Model
end WhiteheadDirect
