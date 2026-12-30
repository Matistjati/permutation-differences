import ModularGame.Lower.TileUpdate
import ModularGame.Lower.Rings

/-!
# Choosing the orientation from the two gap records

A move is stored in the view where the disappearing gap merges to
its left. Its direction, disappearing name and cost are fixed before
inspecting the neighbor.
-/
open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower.Binary
variable {A : Type*}

structure Action (A : Type*) where
  win : A
  lose : A
  front : Bool
  num : ℕ

namespace Action
variable (R : A → Gap) (d : Action A)
def viewed (i : A) := (R i).view d.front
def work := d.num + (viewed R d d.lose).l

/-- Conditions for an update in normalized orientation. -/
structure Fits (u : Bool) (p : A × A) : Prop where
  pair : (d.win,d.lose) = p ∨ (d.win,d.lose) = p.swap
  feasible : d.num ≤ (viewed R d d.win).r
  count : d.num = (viewed R d d.lose).l + if d.front = u then 0 else 1

variable [DecidableEq A]

def middle (i : A) := if i=d.win then (viewed R d i).shift d.num else viewed R d i

def updated (j i : A) :=
  (if i=j then (middle R d i).append (R d.lose).w else middle R d i).view d.front

@[simp] theorem update_view (j i : A) :
    (updated R d j i).view d.front =
    if i=j then (middle R d i).append (R d.lose).w else middle R d i := Gap.view_view _ _

@[simp] theorem middle_win :
    middle R d d.win = (viewed R d d.win).shift d.num := ite_eq_left rfl

theorem middle_ne {i : A} (ne : i ≠ d.win) :
    middle R d i = viewed R d i := ite_eq_right ne

variable {R d} {u : Bool} {p : A × A} {S : Finset A}

omit [DecidableEq A] in
theorem Fits.active (h : Fits R d u p) (hp : p ∈ S.offDiag) :
    d.win ∈ S ∧ d.lose ∈ S ∧ d.win ≠ d.lose := by
  obtain ⟨a,b,c⟩ := mem_offDiag.mp hp
  rcases h.pair with q|q
  · exact mem_offDiag.mp (q.symm ▸ hp)
  · exact mem_offDiag.mp (q.symm ▸ (mem_offDiag.mpr ⟨b,a,c.symm⟩ : p.swap ∈ S.offDiag))

theorem Fits.middle_width (h : Fits R d u p) (i : A) :
    (middle R d i).w = (R i).w := by
  by_cases e : i=d.win
  · rw [e,middle_win,Gap.w_shift _ h.feasible]
    exact Gap.w_view _ _
  · rw [middle_ne _ _ e]
    exact Gap.w_view _ _

theorem Fits.width (h : Fits R d u p) (j i : A) :
    (updated R d j i).w = (R i).w + if i=j then (R d.lose).w else 0 := by
  unfold updated
  rw [Gap.w_view]
  split <;> simp only [Gap.w_append,h.middle_width,add_zero]

end Action

variable (R : A → Gap) (cheap u : Bool)

def chosen (p : A × A) :=
  if cheap then
    if length ((R p.1).view u) ((R p.2).view u) ≤ length ((R p.2).view u) ((R p.1).view u)
      then p else p.swap
  else p

def act (p : A × A) : Action A :=
  if ((R p.2).view u).l ≤ ((R p.1).view u).r
    then ⟨p.1,p.2,u,((R p.2).view u).l⟩
    else ⟨p.2,p.1,!u,((R p.1).view u).r+1⟩

def step (p : A × A) := act R u (chosen R cheap u p)

theorem chosen_pair (p : A × A) : chosen R cheap u p = p ∨ chosen R cheap u p = p.swap := by
  unfold chosen
  split_ifs <;> simp

theorem act_fits (p : A × A) : Action.Fits R (act R u p) u p := by
  unfold act
  split
  next h => exact ⟨.inl rfl,h,by simp [Action.viewed]⟩
  next h =>
    refine ⟨.inr rfl,?_,?_⟩
    · simp [Action.viewed,Gap.rev]; omega
    · simp [Action.viewed,Gap.rev]

theorem step_fits (p : A × A) : Action.Fits R (step R cheap u p) u p := by
  have q := act_fits R u (chosen R cheap u p)
  refine ⟨?_,q.feasible,q.count⟩
  unfold step
  rcases q.pair with e|e <;> rw [e]
  · exact chosen_pair R cheap u p
  · rcases chosen_pair R cheap u p with h|h <;> rw [h] <;> simp

theorem act_length (p : A × A) :
    Action.work R (act R u p) = length ((R p.1).view u) ((R p.2).view u) := by
  unfold act
  split <;> simp only [Action.work,Action.viewed,Gap.view_flip,Gap.rev,length] <;> omega


variable {R u} {n : ℕ} [NeZero n] {I : Type*} [DecidableEq I]
    {M : Matching I (ZMod n)} {x : I → ZMod n} {i : I} (J : A → ZMod n)

def pairAt (p : A × A) := (J p.1,J p.2)

variable {J} {p : A × A}
def InView (R : A → Gap) (J : A → ZMod n) (M N : Matching I (ZMod n)) (x : I → ZMod n)
    (d : Action A) :=
  Edit M N x (bit n d.front) (dir n d.front) (J d.win) (J d.lose)
    (Action.viewed R d d.win) (Action.viewed R d d.lose) d.num

variable (S : Tile M x (bit n u) (dir n u) (J p.1) ((R p.1).view u))
    (T : Tile M x (bit n u) (dir n u) (J p.2) ((R p.2).view u))
    (ok : M.Valid x) (xi : x i = bit n u)
include S T ok xi

omit [DecidableEq I] in
theorem compatible_choice :
    orient cheap M x i (pairAt J p) = pairAt J (chosen R cheap u p) := by
  have a : M.toll x i (pairAt J p) = length ((R p.1).view u) ((R p.2).view u) := by
    change first M x (x i) _ = _
    rw [xi]
    exact first_eq S T ok
  have b : M.toll x i (pairAt J p).swap = length ((R p.2).view u) ((R p.1).view u) := by
    change first M x (x i) _ = _
    rw [xi]
    exact first_eq T S ok
  unfold orient choosePair chosen
  rw [a,b]
  split_ifs <;> rfl

theorem act_correct (fresh : i ∉ M.used) (ne : J p.1 ≠ J p.2) (two : 1 < n) :
    M.toll x i (pairAt J p) = Action.work R (act R u p) ∧
    InView R J M (M.draw x i (pairAt J p)) x (act R u p) := by
  refine ⟨?_,?_⟩
  · rw [act_length]
    change first M x (x i) _ = _
    rw [xi]
    exact first_eq S T ok
  · have eq : M.draw x i (pairAt J p) = moved M x i (bit n u) (J p.1) (J p.2) := by
      unfold draw moved pairAt
      rw [xi]
    rw [eq]
    unfold act
    split
    next h => exact edit_left S T ok fresh (nonzero _ two u) ne xi h
    next h =>
      have e := edit_right S T ok fresh (nonzero _ two u) ne xi (lt_of_not_ge h)
      rw [switch,← turn] at e
      simp only [InView,Action.viewed,Gap.view_flip]
      exact e

theorem step_correct (fresh : i ∉ M.used) (ne : J p.1 ≠ J p.2) (two : 1 < n) :
    charge cheap M x i (pairAt J p) = Action.work R (step R cheap u p) ∧
    InView R J M (after cheap M x i (pairAt J p)) x (step R cheap u p) := by
  unfold after charge step
  rw [compatible_choice cheap S T ok xi]
  rcases chosen_pair R cheap u p with h|h <;> rw [h]
  · exact act_correct S T ok xi fresh ne two
  · exact act_correct (p:=p.swap) T S ok xi fresh ne.symm two

end ModularGame.Lower.Binary
