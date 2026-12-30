import ModularGame.Lower.Mass

/-!
# Capped gap potential

A placement can lower the potential by at most its capped traversal
length. A merge then gains potential in the neighbor. These bounds hold
for the actual surviving name, even if it is the revealed neighbor.
-/
open Finset
noncomputable section
namespace ModularGame.Lower.Binary
open Action

variable {A : Type*} {S : Finset A} {R : A → Gap} {d : Action A}
    {p : A × A} {u : Bool} {j : A} {B B' z : ℝ}

def Gap.value (B : ℝ) (g : Gap) := min B (min (g.l:ℝ) (g.r:ℝ))
def energy (B : ℝ) (S : Finset A) (R : A → Gap) := ∑ i ∈ S, (R i).value B
def clipped (B : ℝ) (R : A → Gap) (d : Action A) := min (work R d : ℝ) (2*B)

@[simp] theorem Gap.value_view (B : ℝ) (g : Gap) (u : Bool) : (g.view u).value B = g.value B := by
  cases u
  · rfl
  · simp [value,rev,min_comm]

theorem Gap.value_le (B : ℝ) (g : Gap) : g.value B ≤ B := min_le_left _ _
theorem Gap.value_l (B : ℝ) (g : Gap) : g.value B ≤ g.l := min_le_of_right_le (min_le_left _ _)
theorem Gap.value_r (B : ℝ) (g : Gap) : g.value B ≤ g.r := min_le_of_right_le (min_le_right _ _)
theorem Gap.value_nonneg (h : 0 ≤ B) (g : Gap) : 0 ≤ g.value B := by unfold value; positivity
theorem Gap.value_shift (B : ℝ) (g : Gap) (k : ℕ) (rk : k ≤ g.r) :
    g.value B ≤ (g.shift k).value B + k := by
  simp only [value,shift,Nat.cast_add,Nat.cast_sub rk ]
  rw [← min_add_add_right,← min_add_add_right]
  apply min_le_min (by simp)
  apply min_le_min (by linarith)
  linarith

theorem energy_le (B : ℝ) (S : Finset A) (R : A → Gap) : energy B S R ≤ total S R := by
  simp only [energy,total,Nat.cast_sum]
  exact sum_le_sum fun i _ => ((R i).value_l B).trans (by exact_mod_cast
    (show (R i).l ≤ (R i).w by unfold Gap.w; omega))

theorem energy_mono (h : B ≤ B') (S : Finset A) (R : A → Gap) :
    energy B S R ≤ energy B' S R := by
  unfold energy Gap.value
  exact sum_le_sum fun _ _ => min_le_min h le_rfl

variable [DecidableEq A]

def gain (B : ℝ) (R : A → Gap) (d : Action A) (j : A) :=
  ((middle R d j).append (R d.lose).w).value B - (middle R d j).value B

theorem gain_nonneg (B : ℝ) (R : A → Gap) (d : Action A) (j : A) : 0 ≤ gain B R d j := by
  apply sub_nonneg.mpr
  unfold Gap.value
  exact min_le_min le_rfl (min_le_min le_rfl (Nat.cast_le.mpr (Nat.le_add_right _ _)))

/-- When the neighbor has opposite excess, adding a block gains z. -/
theorem gain_ge (ne : j ≠ d.win) (light : ((R j).w:ℝ) ≤ B)
    (wide : z ≤ ((R d.lose).w:ℝ)) (bias : ((viewed R d j).r:ℝ)+z ≤ (viewed R d j).l) :
    z ≤ gain B R d j := by
  rw [gain,middle_ne _ _ ne,le_sub_iff_add_le]
  have r := Gap.value_r B (viewed R d j)
  have w : ((viewed R d j).l:ℝ) ≤ B := by
    refine le_trans ?_ light
    rw [← Gap.w_view (R j) d.front]
    unfold viewed
    exact_mod_cast (show ((R j).view d.front).l ≤ ((R j).view d.front).w by unfold Gap.w; omega)
  simp only [Gap.value,Gap.append,Nat.cast_add] at r ⊢
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

theorem potential (fit : Fits R d u p) (hp : p ∈ S.offDiag) (hj : j ∈ S.erase d.lose)
    (hB : 0 ≤ B) :
    energy B S R + gain B R d j ≤ clipped B R d + energy B (S.erase d.lose) (updated R d j) := by
  obtain ⟨win,lose,ne⟩ := fit.active hp
  have win' := mem_erase.mpr ⟨ne,win⟩
  let F (i : A) := (R i).value B
  let G (i : A) := (middle R d i).value B
  let H (i : A) := (updated R d j i).value B
  have e := sum_erase_add _ F lose
  have pair : ∀ i ∈ S.erase d.lose, i ≠ d.win → G i = F i := by
    intro i _ z
    unfold G F
    rw [middle_ne _ _ z]
    simp [viewed]
  have nbr : ∀ i ∈ S.erase d.lose, i ≠ j → H i = G i := by
    intro i _ z
    simp [H,G,updated,z]
  have bump : H j - G j = gain B R d j := by simp [H,G,gain,updated]
  have a := sum_change F G win' pair
  have b := sum_change G H hj nbr
  have loss : F d.win + F d.lose ≤ G d.win + clipped B R d := by
    have low : F d.win ≤ G d.win + d.num := by
      have z := Gap.value_shift B (viewed R d d.win) d.num fit.feasible
      rw [← middle_win] at z
      simpa only [F,G,viewed,Gap.value_view] using z
    have low' : F d.lose ≤ (viewed R d d.lose).l := by
      simpa only [F,viewed,Gap.value_view] using Gap.value_l B (viewed R d d.lose)
    have cap (i : A) : F i ≤ B := Gap.value_le _ _
    have pos : 0 ≤ G d.win := Gap.value_nonneg hB _
    unfold clipped work
    rw [← min_add_add_left,Nat.cast_add]
    exact le_min (by linarith) (by linarith [cap d.win,cap d.lose])
  change (∑ i ∈ S, F i)+gain B R d j ≤ clipped B R d + (∑ i ∈ S.erase d.lose,H i)
  linarith

end ModularGame.Lower.Binary
