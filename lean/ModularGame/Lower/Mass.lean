import ModularGame.Lower.Actions

/-!
# Conservation of the binary counts

At every merge the surviving records gain exactly the new binary
occurrence in total. The squared widths change by twice the product
of the widths of the disappearing gap and its neighbor.
-/
open Finset
noncomputable section
namespace ModularGame.Lower.Binary
open Action

variable {A : Type*} [DecidableEq A] {S : Finset A} {R : A → Gap}
    {d : Action A} {p : A × A} {u : Bool} {j : A}

theorem sum_change {Y : Type*} [AddCommMonoid Y] (F G : A → Y) (hj : j ∈ S)
    (same : ∀ i ∈ S, i ≠ j → G i=F i) :
    (∑ i ∈ S, G i)+F j = (∑ i ∈ S, F i)+G j := by
  rw [← sum_erase_add _ _ hj,← sum_erase_add _ F hj]
  rw [sum_congr rfl (fun i hi => same i (mem_erase.mp hi).2 (mem_erase.mp hi).1),add_right_comm]

def mass (S : Finset A) (R : A → Gap) (v : Bool) : ℕ := ∑ i ∈ S, ((R i).view v).l
def total (S : Finset A) (R : A → Gap) : ℕ := ∑ i ∈ S, (R i).w
def square (S : Finset A) (R : A → Gap) : ℝ := ∑ i ∈ S, ((R i).w:ℝ)^2

omit [DecidableEq A] in
theorem total_mass (S : Finset A) (R : A → Gap) :
    total S R = mass S R false + mass S R true + S.card := by
  simp [total,mass,Gap.w,Gap.rev,sum_add_distrib]

variable (fit : Fits R d u p) (hp : p ∈ S.offDiag) (hj : j ∈ S.erase d.lose)
include fit hp hj

theorem update_mass (v : Bool) :
    mass (S.erase d.lose) (updated R d j) v = mass S R v + if v=u then 0 else 1 := by
  obtain ⟨win,lose,ne⟩ := fit.active hp
  have win' := mem_erase.mpr ⟨ne,win⟩
  let V (g : Gap) := ((g.view d.front).view v).l
  let F (i : A) := ((R i).view v).l
  let G (i : A) := V (middle R d i)
  let H (i : A) := ((updated R d j i).view v).l
  have e := sum_erase_add _ F lose
  have pair : ∀ i ∈ S.erase d.lose, i ≠ d.win → G i = F i := by
    intro i _ z
    unfold G V F
    rw [middle_ne _ _ z]
    simp [viewed]
  have nbr : ∀ i ∈ S.erase d.lose, i ≠ j → H i = G i := by
    intro i _ z
    simp [H,G,V,updated,z]
  have merge : H j = V ((middle R d j).append (R d.lose).w) := by simp [V,H,updated]
  have move : G d.win = V ((viewed R d d.win).shift d.num) := by rw [← middle_win]
  have a := sum_change F G win' pair
  have b := sum_change G H hj nbr
  rw [move] at a
  rw [merge] at b
  have bd := fit.feasible
  have how := fit.count
  change (∑ i ∈ S.erase d.lose, H i) = (∑ i ∈ S,F i) + _
  have g : G j = V (middle R d j) := rfl
  rw [g] at b
  have fw : F d.win = ((R d.win).view v).l := rfl
  have fl : F d.lose = ((R d.lose).view v).l := rfl
  rw [fw] at a
  rw [fl] at e
  cases v <;> cases du : d.front <;> cases u <;>
    simp only [V,viewed,du,Gap.view_false,Gap.view_true,Gap.rev,Gap.shift,Gap.append,
      Gap.w,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] at a b e bd how ⊢ <;> omega

theorem update_total : total (S.erase d.lose) (updated R d j) = total S R := by
  rw [total_mass,total_mass,update_mass fit hp hj,update_mass fit hp hj,
    card_erase_of_mem (fit.active hp).2.1]
  have pos := card_pos.mpr (show S.Nonempty from ⟨_,(fit.active hp).1⟩)
  cases u <;> simp <;> omega

theorem update_square : square (S.erase d.lose) (updated R d j) =
    square S R + 2*(R d.lose).w*(R j).w := by
  let F (i : A) := ((R i).w:ℝ)^2
  let G (i : A) := ((updated R d j i).w:ℝ)^2
  have stay (i : A) (_ : i ∈ S.erase d.lose) (ne : i ≠ j) : G i=F i := by
    simp [G,F,fit.width,ne]
  have e := sum_erase_add _ F (fit.active hp).2.1
  have a := sum_change F G hj stay
  change (∑ i ∈ S.erase d.lose,G i) = (∑ i ∈ S,F i) + _
  have bump : G j = ((R j).w+(R d.lose).w:ℝ)^2 := by simp [G,fit.width]
  rw [bump] at a
  unfold F at *
  linarith

end ModularGame.Lower.Binary
