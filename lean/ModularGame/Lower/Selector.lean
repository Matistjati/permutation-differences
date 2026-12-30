import ModularGame.Lower.Sidon
import Mathlib.Logic.Equiv.Basic

/-!
# An addressed switch on five tags

One mark and its partner are recognized by two membership tests. A third
test chooses one of two tracks and separates distinct partners. The six
reflected tests per sign implement the nested commutator on the tags.
-/
open Finset Function
noncomputable section
namespace ModularGame.Lower

abbrev Tag := ZMod 5
abbrev Cell (P : ℕ) := ZMod P × Tag
abbrev Memory (P : ℕ) (W : Type*) := Cell P × W

def arm (s : Bool) : Tag := if s then 3 else 1
def track (s : Bool) : Tag := if s then 4 else 2

def rotate (s : Bool) (j : Tag) : Tag :=
  if j = 0 then track s else if j = track s then arm s else if j = arm s then 0 else j

@[simp] theorem rotate_zero (s : Bool) : rotate s 0 = track s := by simp [rotate]
@[simp] theorem rotate_arm : ∀ s, rotate s (arm s) = 0 := by decide
@[simp] theorem rotate_track : ∀ s, rotate s (track s) = arm s := by decide
theorem rotate_cross : ∀ s t, s ≠ t → rotate s (track t) = track t := by decide
theorem track_ne_zero : ∀ s, track s ≠ 0 := by decide
theorem arm_ne_zero : ∀ s, arm s ≠ 0 := by decide
theorem arm_ne_track : ∀ s t, arm s ≠ track t := by decide
theorem track_inj : Function.Injective track := by
  intro a b
  exact (by decide : ∀ s t, track s = track t → s=t) a b

def gateA (s b : Bool) : Equiv.Perm Tag :=
  if b then Equiv.swap 0 (arm s) else Equiv.refl _

def gateB (s b : Bool) : Equiv.Perm Tag :=
  if b then Equiv.swap (arm s) (track s) else Equiv.refl _

def six (s a b c : Bool) (j : Tag) : Tag :=
  let A := gateA s a
  let B := gateB s b
  let C := gateA s c
  B (A (B (A (C (A (B (A (B (C j)))))))))

set_option maxHeartbeats 600000 in
theorem six_eq : ∀ s a b c j, six s a b c j =
    if a && b && c then rotate s j else j := by decide

variable {P : ℕ} [NeZero P] {U : Finset (ZMod P)} {x y h : ZMod P}

def side (v : ZMod P) : Bool := decide (v.val < (-v).val)
def sign (h y : ZMod P) : Bool := side (h - 2*y)
def active (U : Finset (ZMod P)) (h y : ZMod P) : Prop := y ∈ U ∧ h-y ∈ U

instance (U : Finset (ZMod P)) (h y : ZMod P) : Decidable (active U h y) := by
  unfold active
  infer_instance

theorem side_neg {v : ZMod P} (same : side v = side (-v)) : v = -v := by
  apply ZMod.val_injective
  simp only [side,neg_neg,decide_eq_decide] at same
  omega

omit [NeZero P] in
theorem active_pair (hx : x ∈ U) (hy : y ∈ U) : active U (x+y) x := by
  exact ⟨hx,by simpa only [add_sub_cancel_left] using hy⟩

theorem active_unique (sidon : UniqueSums U) (hx : active U h x) (hy : active U h y)
    (same : sign h x = sign h y) : x=y := by
  rcases sidon x hx.1 (h-x) hx.2 y hy.1 (h-y) hy.2 (by abel) with e|e
  · exact e
  have neg : h-2*y = -(h-2*x) := by rw [e]; ring
  unfold sign at same
  rw [neg] at same
  have e2 : x+x = y+y := by
    have d := side_neg same
    rw [e] at d ⊢
    linear_combination -d
  exact (sidon x hx.1 x hx.1 y hy.1 y hy.1 e2).elim id id

/-- The selected three-cycle on each row. -/
def switched (U : Finset (ZMod P)) (h : ZMod P) (v : Cell P) : Cell P :=
  (v.1, if active U h v.1 then rotate (sign h v.1) v.2 else v.2)

omit [NeZero P] in
theorem switched_own (hx : active U h x) (j : Tag) :
    switched U h (x,j) = (x,rotate (sign h x) j) := by simp [switched,hx]

theorem switched_sameTrack (sidon : UniqueSums U) (hx : active U h x) (ne : y ≠ x) :
    switched U h (y,track (sign h x)) = (y,track (sign h x)) := by
  by_cases hy : active U h y
  · rw [switched_own hy, rotate_cross _ _ (fun b => ne (active_unique sidon hy hx b))]
  · simp [switched,hy]

omit [NeZero P] in
/-- Equality of the two six-query routines with the selected switch. -/
theorem six_both (U : Finset (ZMod P)) (h y : ZMod P) (j : Tag) :
    (y, six true (decide (y ∈ U)) (decide (h-y ∈ U)) (decide (sign h y = true))
       (six false (decide (y ∈ U)) (decide (h-y ∈ U)) (decide (sign h y = false)) j)) =
      switched U h (y,j) := by
  rw [six_eq,six_eq]
  by_cases a : y ∈ U <;> by_cases b : h-y ∈ U <;> cases e : sign h y <;>
    simp [switched,active,a,b,e]

end ModularGame.Lower
