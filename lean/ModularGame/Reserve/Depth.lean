import ModularGame.Reserve.Branches

/-!
# Induction on an upper bound for the depth

For a uniform bound we use the same w and Λ throughout the tree.
The rounded fifth root is recomputed at each recursive call and
is nonincreasing down the tree.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Adaptive

universe u v
variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {x : I → G} {T w Λ L M F : ℕ} {S : Finset G}
  {a b : I ≃ G} {r : Report} {child : Child.{u}} {rate : ℝ}

theorem layer (kids : Supported child (Fintype.card G) rate) (nn : 0 ≤ rate)
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (lo : Fintype.card G ≤ T^5) (hi : T^5 ≤ 32*Fintype.card G)
    (wp : 1024 ≤ w) (big : Fintype.card G < 2^w) (base : w^200 ≤ Λ) :
    Achieved child x T w Λ (Fintype.card G*rate+nodeCap (Fintype.card G) T Λ) := by
  have inc : nodeCap (Fintype.card G) T Λ ≤ Fintype.card G*rate+nodeCap (Fintype.card G) T Λ :=
    le_add_of_nonneg_left (by positivity)
  rcases lt_or_ge T (Λ^100) with small|large
  · exact (fourth_branch child size zero lo small big wp base).enlarge inc
  let L := T*Λ^10
  have B : Base (Fintype.card G) T w Λ L (Fintype.card G ⌈/⌉ L^2) :=
    ⟨lo,hi,wp,big,base,large,rfl,rfl⟩
  rcases B.split x size with heavy|light
  · exact (heavy_branch child size zero B heavy).enlarge inc
  exact moderate kids nn size zero B light

theorem rounded_mono {m n : ℕ} (h : m ≤ n) : rounded m ≤ rounded n :=
  Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by norm_num))

def levels (j n Λ : ℕ) := (j:ℝ) * perItem (rounded n) Λ

theorem levels_nn (j n Λ : ℕ) : 0 ≤ levels j n Λ := by
  unfold levels perItem
  positivity

theorem levels_mono {m n : ℕ} (h : m ≤ n) (j Λ : ℕ) :
    levels j m Λ ≤ levels j n Λ := by
  unfold levels perItem
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (rounded_mono h)) (by positivity)) (by positivity)

theorem one_more (j n Λ : ℕ) :
    n*levels j n Λ + nodeCap n (rounded n) Λ = n*levels (j+1) n Λ := by
  unfold levels nodeCap
  rw [Nat.cast_succ]
  ring

def ReadyDepth (j w Λ : ℕ) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    Fintype.card H < 2^j → ∀ z : H → H, ∑ i, z i = 0 →
      ∃ (r : Report) (p t : Equiv.Perm H),
        program w Λ j H z r p t ∧ (∀ i, z i = p i + t i) ∧
        Solves z r (Fintype.card H * levels j (Fintype.card H) Λ)

theorem ReadyDepth.supply {n j : ℕ} (a : ReadyDepth.{u} j w Λ) (big : n < 2^(j+1)) :
    Supported (program.{u} w Λ j) n (levels j n Λ) := by
  intro H _ _ _ half z zero
  rw [pow_succ] at big
  have small : Fintype.card H < 2^j := by omega
  obtain ⟨r,p,t,run,out,lim,one,pay,ok⟩ := a H small z zero
  exact ⟨r,p,t,run,out,lim,one,pay.trans (mul_le_mul_of_nonneg_left
    (levels_mono (by omega : Fintype.card H ≤ n) _ _) (by positivity)),ok⟩

theorem by_depth (wp : 1024 ≤ w) (base : w^200 ≤ Λ) {j : ℕ} (le : j ≤ w) :
    ReadyDepth.{u} j w Λ := by
  induction j with
  | zero =>
    intro H _ _ _ small
    rw [pow_zero] at small
    exact (small.not_ge Fintype.card_pos).elim
  | succ j ih =>
    intro H _ _ _ small z zero
    have kids := (ih (by omega)).supply small
    have big := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    have solve := layer kids (levels_nn _ _ _) rfl zero
      (rounded_lo _) (rounded_hi _ Fintype.card_pos) wp big base
    rw [one_more] at solve
    obtain ⟨r,p,t,run,lim,one,pay⟩ := solve
    exact ⟨r,p,t,run,run.sum,lim,one,pay,p,t,run.sum⟩

theorem at_root (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (wp : 1024 ≤ w) (big : Fintype.card G < 2^w) (base : w^200 ≤ Λ) :
    Achieved (program w Λ (w-1)) x (rounded (Fintype.card G)) w Λ
      (Fintype.card G * levels w (Fintype.card G) Λ) := by
  have last : w-1+1 = w := by omega
  have depth : ReadyDepth.{u} (w-1) w Λ := by_depth wp base (Nat.sub_le _ _)
  have kids := depth.supply (n:=Fintype.card G) (by rwa [last])
  have run := layer kids (levels_nn _ _ _) size zero
    (rounded_lo _) (rounded_hi _ Fintype.card_pos) wp big base
  rwa [one_more,last] at run

end ModularGame.Reserve
