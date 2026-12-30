import ModularGame.Long.Outcome

/-!
# Lifting a success law through the random preparation
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Matching Mixing Samples Support

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M N : Matching I G} {x : I → G} {j w ℓ D : ℕ}

theorem compare_shuffled {u v : Matching I G → ℝ}
    (le : ∀ N, Shuffled x M j N → u N ≤ v N) : forecast x u j M ≤ forecast x v j M := by
  induction j generalizing M with
  | zero => exact le M (.done _)
  | succ j ih =>
    rw [forecast,forecast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro e he
    exact ih fun N h => le N (.step he h)

theorem scale_forecast (x : I → G) (f : Matching I G → ℝ) (M : Matching I G) (j : ℕ) (r : ℝ) :
    forecast x (fun N => r*f N) j M = r*forecast x f j M := by
  induction j generalizing M with
  | zero => rfl
  | succ j ih =>
    simp only [forecast,ih,← mul_sum,mul_div_assoc]

namespace Spin

variable {A : Type*} {valid : A → Prop} {P : Matching I G → Prop}

def mixed (ok : M.Valid x) (mp : 0 < M.holes.card) (j : ℕ)
    (run : Matching I G → Spin valid) : Spin valid :=
  ⟨forecast x (fun N => (run N).mass) j M,
   fun u => forecast x (fun N => (run N).next u) j M,
   (Append.forecast_const ok mp 0 j).symm.le.trans (forecast_mono x (fun N => (run N).nn) M j),
   (forecast_mono x (fun N => (run N).le) M j).trans_eq (Append.forecast_const ok mp 1 j),
   Moment.forecast ok j (eval:=fun N => (run N).next) (fun N _ _ => (run N).moment)⟩

theorem mixed_lower (ok : M.Valid x) (mp : 0 < M.holes.card)
    (run : Matching I G → Spin valid) {r q : ℝ} (rp : 0 ≤ r)
    (good : ∀ N, Shuffled x M j N → P N → r ≤ (run N).mass)
    (tail : forecast x (fun N => flag (¬ P N)) j M ≤ q) :
    r*(1-q) ≤ (mixed ok mp j run).mass := by
  have line (N : Matching I G) (s : Shuffled x M j N) :
      r ≤ (run N).mass + r*flag (¬ P N) := by
    by_cases h : P N
    · simpa [flag,h] using good N s h
    simpa [flag,h] using (run N).nn
  have le := compare_shuffled line
  rw [Append.forecast_const ok mp,forecast_add,scale_forecast] at le
  change _ ≤ forecast x (fun N => (run N).mass) j M
  linarith only [le,mul_le_mul_of_nonneg_left tail rp]

end Spin

variable [DecidableEq I] {pay : Finset I → Prop} {P : Matching I G → Prop}

def prepared (ok : M.Valid x) (mp : 0 < M.holes.card) (w : ℕ)
    (branch : ∀ N, Shuffled x M (Few.steps M.holes.card w) N → P N →
      Spin (Progress N x ℓ D pay)) :
    Spin (Outcome M x w ℓ D pay) :=
  Spin.mixed ok mp (Few.steps M.holes.card w) (fun N =>
    Spin.test (Shuffled x M (Few.steps M.holes.card w) N) (fun s =>
      Spin.test (P N) (fun h => (branch N s h).refine
        (fun _ out => ⟨N,s,s.valid ok,s.same,s.holes ok,out⟩))))

theorem prepared_lower (ok : M.Valid x) (mp : 0 < M.holes.card)
    (branch : ∀ N, Shuffled x M (Few.steps M.holes.card w) N → P N →
      Spin (Progress N x ℓ D pay))
    (good : ∀ N s h, 9/256 ≤ (branch N s h).mass)
    (tail : forecast x (fun N => flag (¬ P N)) (Few.steps M.holes.card w) M ≤ 1/4) :
    1/64 ≤ (prepared ok mp w branch).mass := by
  apply (show (1:ℝ)/64 ≤ 9/256*(1-1/4) by norm_num).trans
  unfold prepared
  apply Spin.mixed_lower _ _ _ (by norm_num) _ tail
  intro N s h
  rw [Spin.test,dite_eq_left s,Spin.test,dite_eq_left h]
  exact good N s h

theorem Progress.mono {pay' : Finset I → Prop} {D' : ℕ}
    (p : Progress M x ℓ D pay N) (de : D ≤ D') (can : ∀ A, pay A → pay' A) :
    Progress M x ℓ D' pay' N := by
  obtain ⟨h,k,X,q,S,T,fee,g,hi,lo,bill,rule,sub⟩ := p.run
  exact ⟨p.valid,p.less,p.cap,p.gain.trans (Nat.mul_le_mul_right _ de),
    h,k,X,q,S,T,fee,g,hi,lo,bill,fun i => ⟨can _ (rule i).1,(rule i).2⟩,sub⟩

end ModularGame.Long
