import ModularGame.Reserve.Main

/-!
# Bounds for every permitted process

Existence and the uniform bound are separate results. The latter is
useful when the choice of profiles, lifts, orders or representatives
is not fixed. It concerns a whole process, including its probabilities
and retries. A single random execution need not obey its mean bound.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Adaptive

universe u v
variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {x : I → G} {T w Λ : ℕ} {a b : I ≃ G} {r : Report}
  {child : Child.{u}} {rate : ℝ}

def ChildBound (child : Child.{u}) (n : ℕ) (rate : ℝ) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    2*Fintype.card H ≤ n → ∀ {z : H → H} {r : Report} {p t : Equiv.Perm H},
      child H z r p t → Solves z r (Fintype.card H * rate)

theorem Layer.sound (run : Layer child x T w Λ r a b)
    (kids : ChildBound child (Fintype.card G) rate) (nn : 0 ≤ rate)
    (wp : 1024 ≤ w) (big : Fintype.card G < 2^w) (base : w^200 ≤ Λ)
    (tp : 0 < T) :
    Solves x r (Fintype.card G*rate+nodeCap (Fintype.card G) T Λ) := by
  have size := Fintype.card_congr a
  have out : Witness x := ⟨a,b,run.sum⟩
  have inc : nodeCap (Fintype.card G) T Λ ≤ Fintype.card G*rate+nodeCap (Fintype.card G) T Λ :=
    le_add_of_nonneg_left (by positivity)
  have wp' : 0 < w := by omega
  cases run with
  | fourth _ h =>
    have lp : 0 < Λ := lt_of_lt_of_le (by positivity) base
    exact ⟨h.tends size,rfl,((h.bound size (by positivity) big (by omega)).trans
      (fourth_cap wp base)).trans inc,out⟩
  | heavy large _ picked inside proc _ =>
    rw [← picked] at inside
    have fee := (add_le_add le_rfl (proc.bound wp' big le_rfl
      (Hierarchy.initial inside))).trans (Hierarchy.initial_bound _ _ wp' big)
    exact ⟨⟨proc.tends.1.const_add _,proc.tends.2⟩,rfl,
      (fee.trans large.heavy_bound).trans inc,out⟩
  | short h _ direct =>
    obtain ⟨lim,one,fee,_⟩ := direct.1.check size
    refine ⟨lim.add _,one,le_trans ?_ inc,out⟩
    rw [Report.add]
    dsimp only
    rw [add_comm]
    exact (add_le_add fee le_rfl).trans h.direct_bound
  | @walk L M F S a' b' r' k h walk =>
    obtain ⟨⟨lim,fee,_,hi,_⟩,lo⟩ := walk.used.check
    have work : (r'.add (initCap (Fintype.card G) L Λ)).pay ≤
        initCap (Fintype.card G) L Λ + attemptCap (Fintype.card G) L w Λ :=
      add_le_add le_rfl fee
    have pos : 0 ≤ initCap (Fintype.card G) L Λ + attemptCap (Fintype.card G) L w Λ := by
      unfold initCap attemptCap flightCap finalCap
      positivity
    exact ⟨(lim.add _).retry lo hi,rfl,
      ((Report.retry_cost (b:=r'.add (initCap (Fintype.card G) L Λ)) lo work pos).trans
        h.size.attempt_bound).trans inc,out⟩
  | @subgroup L M F S a' b' K _ _ data p t f h d _ calls _ _ =>
    have half : 2*Fintype.card K ≤ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact half_order d.proper
    obtain ⟨lim,one,fee,_⟩ := d.total_check (fun i => kids K half (calls i))
    refine ⟨lim.add _,one,?_,out⟩
    change initCap _ _ _ + (d.total data).pay ≤ _
    linarith only [fee,h.size.return_bound]

def DepthBound (j w Λ : ℕ) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    Fintype.card H < 2^j → ∀ {z : H → H} {r : Report} {p t : Equiv.Perm H},
      program w Λ j H z r p t → Solves z r (Fintype.card H * levels j (Fintype.card H) Λ)

theorem DepthBound.supply {n j : ℕ} (a : DepthBound.{u} j w Λ) (big : n < 2^(j+1)) :
    ChildBound (program.{u} w Λ j) n (levels j n Λ) := by
  intro H _ _ _ half z q p t run
  rw [pow_succ] at big
  obtain ⟨lim,one,pay,valid⟩ := a H (by omega) run
  exact ⟨lim,one,pay.trans (mul_le_mul_of_nonneg_left
    (levels_mono (by omega : Fintype.card H ≤ n) _ _) (by positivity)),valid⟩

theorem round_pos (n : ℕ) (np : 0 < n) : 0 < rounded n := by
  by_contra! h
  have b := rounded_lo n
  rw [show rounded n = 0 by omega] at b
  norm_num at b
  omega

theorem depth_bound (wp : 1024 ≤ w) (base : w^200 ≤ Λ) {j : ℕ} (le : j ≤ w) :
    DepthBound.{u} j w Λ := by
  induction j with
  | zero =>
    intro H _ _ _ small
    rw [pow_zero] at small
    exact (small.not_ge Fintype.card_pos).elim
  | succ j ih =>
    intro H _ _ _ small z q p t run
    have big := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    rw [program] at run
    have valid := run.sound ((ih (by omega)).supply small) (levels_nn _ _ _) wp big base
      (round_pos _ Fintype.card_pos)
    rwa [one_more] at valid

theorem any_root
    (run : Layer (program w Λ (w-1)) x (rounded (Fintype.card G)) w Λ r a b)
    (wp : 1024 ≤ w) (big : Fintype.card G < 2^w) (base : w^200 ≤ Λ) :
    Solves x r (Fintype.card G * levels w (Fintype.card G) Λ) := by
  have last : w-1+1 = w := by omega
  have depth : DepthBound.{u} (w-1) w Λ := depth_bound wp base (Nat.sub_le _ _)
  have kids := depth.supply (n:=Fintype.card G) (by rwa [last])
  have valid := run.sound kids (levels_nn _ _ _) wp big base (round_pos _ Fintype.card_pos)
  rwa [one_more,last] at valid

end ModularGame.Reserve
