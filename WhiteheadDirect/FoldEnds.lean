import WhiteheadDirect.FoldDiagram

/-!
# The oriented ends of a single fold

For two equally labelled ends with a common vertex, keep the first
edge and delete the second. Its two ends map to the corresponding
ends of the first edge, regardless of the initial orientations.
-/

namespace WhiteheadDirect.Model
universe u

/-- The remaining edges are numbered without changing their orientations. -/
structure EndFold (m : Model.{u}) (a b : Fin m.edges × Bool) (v e : ℕ)
    extends EndQuotient m v e where
  number : Fin e ≃ {i : Fin m.edges // i ≠ b.1}
  image : ∀ t, ((number (send t).1).val,(send t).2) = t ∨
    (t = b ∧ ((number (send t).1).val,(send t).2) = a) ∨
    (t = reverseEnd b ∧ ((number (send t).1).val,(send t).2) = reverseEnd a)

namespace EndFold

variable {m : Model.{u}} {a b : Fin m.edges × Bool} {v e : ℕ}

theorem survivor (d : EndFold m a b v e) (j : Fin m.edges) (hj : j ≠ b.1) :
    (d.number (d.send (j,true)).1).val = j := by
  rcases d.image (j,true) with h|⟨h,_⟩|⟨h,_⟩
  · exact congrArg Prod.fst h
  · exact (hj (congrArg Prod.fst h)).elim
  · exact (hj (congrArg Prod.fst h)).elim

section Redirect

variable {E : Type*} [DecidableEq E]

private def redirect (a b t : E × Bool) : E × Bool :=
  if t.1 = b.1 then (if t.2 = b.2 then a else reverseEnd a) else t

private theorem cases_end (t b : E × Bool) :
    t.1 ≠ b.1 ∨ t = b ∨ t = reverseEnd b := by
  by_cases h : t.1 = b.1
  · right
    by_cases h' : t.2 = b.2
    · exact .inl (Prod.ext h h')
    · exact .inr (Prod.ext h (Bool.eq_not_of_ne h'))
  · exact .inl h

@[simp] private theorem redirect_self (a b : E × Bool) : redirect a b b = a := by
  simp [redirect]

@[simp] private theorem redirect_other (a b : E × Bool) :
    redirect a b (reverseEnd b) = reverseEnd a := by
  simp [redirect,reverseEnd]

private theorem redirect_remaining {a b : E × Bool} (ne : a.1 ≠ b.1) (t : E × Bool) :
    (redirect a b t).1 ≠ b.1 := by
  rcases cases_end t b with h|rfl|rfl
  · simpa only [redirect,if_neg h] using h
  · simpa only [redirect_self] using ne
  · rw [redirect_other]
    exact ne

private theorem redirect_reverse (a b t : E × Bool) :
    redirect a b (reverseEnd t) = reverseEnd (redirect a b t) := by
  rcases cases_end t b with h|rfl|rfl
  · exact (if_neg h).trans (congrArg reverseEnd (if_neg h).symm)
  · rw [redirect_self,redirect_other]
  · rw [reverseEnd_twice,redirect_other,redirect_self,reverseEnd_twice]

end Redirect

/-- Any surjective vertex map identifying the two tips is compatible
with this fold. The two base vertices already agree before quotienting. -/
theorem exists_fold (p : Fin m.vertices → Fin v) (hp : Function.Surjective p)
    (ne : a.1 ≠ b.1) (lab : m.X.label a = m.X.label b) (base : m.X.vertex a = m.X.vertex b)
    (tips : p (m.X.vertex (reverseEnd a)) = p (m.X.vertex (reverseEnd b))) :
    ∃ e : ℕ, ∃ d : EndFold m a b v e, e < m.edges ∧ d.vert = p := by
  let E := {i : Fin m.edges // i ≠ b.1}
  let n := Fintype.card E
  let number : Fin n ≃ E := (Fintype.equivFin E).symm
  let decode : Fin n × Bool → Fin m.edges × Bool := fun c => ((number c.1).val,c.2)
  have inj : Function.Injective decode := by
    intro x y he
    have hs := congrArg Prod.snd he
    exact Prod.ext (number.injective (Subtype.ext (congrArg Prod.fst he))) hs
  let send : Fin m.edges × Bool → Fin n × Bool := fun t =>
    (number.symm ⟨(redirect a b t).1,redirect_remaining ne t⟩,(redirect a b t).2)
  have action (t : Fin m.edges × Bool) : decode (send t) = redirect a b t := by
    simp [decode,send]
  have onto : Function.Surjective send := by
    intro c
    refine ⟨decode c,inj ?_⟩
    rw [action,redirect,if_neg (number c.1).property]
  have rev (t : Fin m.edges × Bool) :
      send (reverseEnd t) = reverseEnd (send t) := by
    apply inj
    change decode (send (reverseEnd t)) = reverseEnd (decode (send t))
    rw [action,action,redirect_reverse]
  have same (t : Fin m.edges × Bool) :
      p (m.X.vertex (decode (send t))) = p (m.X.vertex t) ∧
      m.X.label (decode (send t)) = m.X.label t := by
    rw [action]
    rcases cases_end t b with h|rfl|rfl
    · rw [redirect,if_neg h]
      exact ⟨rfl,rfl⟩
    · rw [redirect_self]
      exact ⟨congrArg p base,lab⟩
    · rw [redirect_other]
      refine ⟨tips,?_⟩
      exact (m.disks.consistent a.1 a.2).trans
        ((congrArg m.X.opp lab).trans (m.disks.consistent b.1 b.2).symm)
  have compatible (s t : Fin m.edges × Bool) (he : send s = send t) :
      p (m.X.vertex s) = p (m.X.vertex t) ∧ m.X.label s = m.X.label t := by
    have hs := same s
    rw [he] at hs
    exact ⟨hs.1.symm.trans (same t).1,hs.2.symm.trans (same t).2⟩
  have image (t : Fin m.edges × Bool) :
      decode (send t) = t ∨ (t = b ∧ decode (send t) = a) ∨
        (t = reverseEnd b ∧ decode (send t) = reverseEnd a) := by
    rw [action]
    rcases cases_end t b with h|rfl|rfl
    · exact .inl (if_neg h)
    · exact .inr (.inl ⟨rfl,redirect_self _ _⟩)
    · exact .inr (.inr ⟨rfl,redirect_other _ _⟩)
  have hn : n < m.edges := by
    rw [← Fintype.card_fin m.edges]
    exact Fintype.card_subtype_lt (p := fun i => i ≠ b.1) (not_not.mpr rfl)
  exact ⟨n,⟨EndQuotient.of_surjective p send hp onto rev compatible,number,image⟩,hn,rfl⟩

end EndFold
end WhiteheadDirect.Model
