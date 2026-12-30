import ModularGame.Lower.Align

/-!
# Updating the clean records

A nonexceptional insertion cannot create an additional unclean name.
The neighboring gap may be the survivor of the selected pair.
-/
open Finset ModularGame.Matching Function
noncomputable section
namespace ModularGame.Lower.Binary
open Action
variable {A I : Type*} [DecidableEq A] {n : ℕ}

def shiftHole (J : A → ZMod n) (d : Action A) (i : A) :=
  if i=d.win then J i+d.num • dir n d.front else J i

variable {R : A → Gap} {J : A → ZMod n} {K S : Finset A} {σ : Equiv.Perm A}
    {M N : Matching I (ZMod n)} {x : I → ZMod n} {v u : Bool} {p : A × A}
    {d : Action A} {i j : A}

theorem middle_low (R : A → Gap) (J : A → ZMod n) (d : Action A) (i : A) :
    (middle R d i).left (bit n d.front) (dir n d.front) (shiftHole J d i) =
    low R J d.front i := by
  unfold middle shiftHole
  split
  · rw [Gap.left_shift]; rfl
  · rfl

theorem middle_high (fit : Fits R d u p) (J : A → ZMod n) (i : A) :
    (middle R d i).right (bit n d.front) (dir n d.front) (shiftHole J d i) =
    high R J d.front i := by
  unfold middle shiftHole
  split
  next e =>
    subst i
    rw [Gap.right_shift _ _ _ _ fit.feasible]
    rfl
  · rfl

theorem update_low (R : A → Gap) (J : A → ZMod n) (d : Action A) (j i : A) :
    low (updated R d j) (shiftHole J d) d.front i = low R J d.front i := by
  rw [low,update_view]
  split <;> exact middle_low _ _ _ _

theorem update_high (fit : Fits R d u p) (i : A)
    (join : high R J d.front j = low R J d.front d.lose) :
    high (updated R d j) (shiftHole J d) d.front i =
    high R J d.front (if i=j then d.lose else i) := by
  rw [high,update_view]
  split
  next e =>
    subst i
    have e₁ := middle_high fit J j
    rw [Gap.right_width] at e₁
    rw [Gap.right_width,Gap.w_append,add_smul,← add_assoc]
    change (middle R d j).left _ _ _ + _ + _ = _
    rw [e₁,join]
    unfold high low
    rw [Gap.right_width,Gap.w_view]
  · exact middle_high fit J _

theorem update_high_other (fit : Fits R d u p) (J : A → ZMod n) (ne : i ≠ j) :
    high (updated R d j) (shiftHole J d) d.front i = high R J d.front i := by
  rw [high,update_view,ite_eq_right ne]
  exact middle_high fit J _

variable (q : Align R J K σ M x d.front) (win : d.win ∈ K) (lose : d.lose ∈ K)
    (fit : Fits R d u p) (edit : InView R J M N x d)
include q win

theorem shifted_inj (fit : Fits R d u p) : Set.InjOn (shiftHole J d) ↑K := by
  have special (k : A) (hk : k ∈ K) (eq : J k=J d.win + d.num • dir n d.front) :
      k=d.win := by
    have z := (q.tile _ win).rest.zone (q.tile _ win).hole fit.feasible
    rw [← eq] at z
    exact q.inj hk win (z.free (q.tile _ hk).hole).symm
  intro i hi j hj e
  unfold shiftHole at e
  split at e <;> split at e
  · exact (by rename_i a b; exact a.trans b.symm)
  next a _ => rw [a] at e; exact a.trans (special j hj e.symm).symm
  next _ b => rw [b] at e; exact (special i hi e).trans b.symm
  · exact q.inj hi hj e

include lose edit

theorem middle_inside (hi : i ∈ K.erase d.lose) :
    Inside N x (bit n d.front) (dir n d.front) (shiftHole J d i) (middle R d i) := by
  obtain ⟨il,inK⟩ := mem_erase.mp hi
  unfold shiftHole middle
  split
  next e => subst i; exact edit.survive
  next iw =>
    exact edit.keep _ _ (q.tile _ inK) (fun e => iw (q.inj inK win e))
      (fun e => il (q.inj inK lose e))


include fit
theorem clean_update (circle : Circle S σ) (two : 1 < S.card) (sub : K ⊆ S) :
    Align (updated R d (neighbor d.front d.lose σ)) (shiftHole J d) (K.erase d.lose)
      (cut d.front d.lose σ) N x d.front := by
  let j := neighbor d.front d.lose σ
  have join (hj : j ∈ K) : high R J d.front j = low R J d.front d.lose :=
    (q.adj j hj _ lose).mpr (neighbor_eq.mp rfl)
  let next (i : A) := if i=j then d.lose else i
  have member (i : A) (hi : i ∈ K) : next i ∈ K := by
    unfold next; split <;> assumption
  have right (i : A) (hi : i ∈ K) :
      high (updated R d j) (shiftHole J d) d.front i = high R J d.front (next i) := by
    by_cases h : i=j
    · exact update_high fit i (join (h ▸ hi))
    · rw [update_high_other fit J h]; simp [next,h]
  have next_edge (i : A) (hi : i ∈ K.erase d.lose) :
      face d.front σ (next i) = face d.front (cut d.front d.lose σ) i :=
    (cut_edge (mem_erase.mp hi).1).symm
  refine ⟨(shifted_inj q win fit).mono (show (↑(K.erase d.lose) : Set A) ⊆ ↑K from
    fun _ hi => (mem_erase.mp hi).2),?_,?_⟩
  · intro i hi
    obtain ⟨il,inK⟩ := mem_erase.mp hi
    have old := middle_inside q win lose edit hi
    have inside : Inside N x (bit n d.front) (dir n d.front) (shiftHole J d i)
        ((updated R d j i).view d.front) := by
      rw [update_view]
      split
      next eq =>
        subst i
        refine old.glue ?_
        rw [middle_high fit,join inK,← Gap.w_view (R d.lose) d.front]
        exact edit.filled
      · exact old
    refine inside.tile ?_ ?_
    · change Open N x (low (updated R d j) (shiftHole J d) d.front i)
      rw [update_low]
      exact edit.spare _ (q.tile i inK).left
        (fun e => il (q.low_inj lose inK e).symm)
    · change Open N x (high (updated R d j) (shiftHole J d) d.front i)
      rw [right i inK]
      refine edit.spare _ (q.tile _ (member i inK)).right ?_
      intro bad
      have edge := (q.adj _ (member i inK) _ lose).mp bad.symm
      by_cases h : i=j
      · rw [show next i=d.lose by simp [next,h]] at edge
        exact (circle.face _).distinct two (sub lose) edge
      · rw [show next i=i by simp [next,h]] at edge
        exact h (neighbor_eq.mpr edge)
  · intro i hi k hk
    have ik := (mem_erase.mp hi).2
    have kk := (mem_erase.mp hk).2
    rw [right i ik,update_low,q.adj _ (member _ ik) _ kk,next_edge i hi]

end ModularGame.Lower.Binary
