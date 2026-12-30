import ModularGame.Long.Preparation

/-!
# Unconditional preparation

The randomization is an explicit sequence of uniform flips.
The continuation receives the trace by construction, with no
test of reachability or of a spectral condition.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Long Mixing

variable {G I A : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {valid : A → Prop} {j w ℓ D : ℕ}

def flips {M : Matching I G} (ok : M.Valid x) (mp : 0 < M.holes.card) (j : ℕ)
    (out : ∀ N, Shuffled x M j N → Spin valid) : Spin valid :=
  match j with
  | 0 => out M (.done M)
  | j+1 =>
    haveI : Nonempty ↥(events M) := (card_pos.mp (Nat.cast_pos.mp (event_pos mp))).to_subtype
    Spin.draw fun e : ↥(events M) =>
      flips (swap_valid ok e.property) (by rwa [swap_size ok e.property]) j
        (fun N path => out N (.step e.property path))

theorem flips_mass (ok : M.Valid x) (mp : 0 < M.holes.card)
    (out : ∀ N, Shuffled x M j N → Spin valid) {value : Matching I G → ℝ}
    (line : ∀ N h, value N ≤ (out N h).mass) :
    forecast x value j M ≤ (flips ok mp j out).mass := by
  induction j generalizing M with
  | zero => exact line M (.done M)
  | succ j ih =>
    rw [forecast,flips]
    simp only [Spin.draw,avg,Fintype.card_coe]
    rw [← sum_attach (events M)]
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
    intro e _
    exact ih _ _ _ (fun N path => line N (.step e.property path))

variable [DecidableEq I] {pay : Finset I → Prop}

def prepare (ok : M.Valid x) (mp : 0 < M.holes.card) (w : ℕ)
    (branch : ∀ N, Shuffled x M (Few.steps M.holes.card w) N → Spin (Progress N x ℓ D pay)) :
    Spin (Outcome M x w ℓ D pay) :=
  flips ok mp (Few.steps M.holes.card w) (fun N path =>
    (branch N path).refine (fun _ out =>
      ⟨N,path,path.valid ok,path.same,path.holes ok,out⟩))

theorem prepare_mass (ok : M.Valid x) (mp : 0 < M.holes.card) (w : ℕ)
    (branch : ∀ N, Shuffled x M (Few.steps M.holes.card w) N → Spin (Progress N x ℓ D pay))
    {P : Matching I G → Prop}
    (enough : ∀ N path, P N → 9/256 ≤ (branch N path).mass)
    (fail : forecast x (fun N => flag (¬ P N)) (Few.steps M.holes.card w) M ≤ 1/4) :
    1/64 ≤ (prepare ok mp w branch).mass := by
  let value := fun N => 9/256 + (-(9/256))*flag (¬ P N)
  have low : 1/64 ≤ forecast x value (Few.steps M.holes.card w) M := by
    unfold value
    rw [forecast_add,Append.forecast_const ok mp,scale_forecast]
    linarith only [fail]
  apply low.trans
  apply flips_mass
  intro N path
  change value N ≤ (branch N path).mass
  by_cases test : P N
  · simpa [value,flag,test] using enough N path test
  simpa [value,flag,test] using (branch N path).nn

end ModularGame.Operational
