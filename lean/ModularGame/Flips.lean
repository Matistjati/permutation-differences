import ModularGame.Stock

/-!
# A successful preparation trace with controlled work

The estimates on success probability and expected path lengths
concern the same random flips. Averaging the path work plus a penalty
for failure gives a successful trace with an explicit work bound.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M N : Matching I G} {x : I → G} {k z w : ℕ}

inductive Flips (x : I → G) : Matching I G → ℕ → Matching I G → ℕ → Prop
  | nil (M : Matching I G) : Flips x M 0 M 0
  | step {M N : Matching I G} {e : G × G} {k z : ℕ} (choice : e ∈ events M)
      (later : Flips x (swap M x e) k N z) :
      Flips x M (k+1) N ((M.path x e.1 e.2).card+z)

theorem Flips.valid (run : Flips x M k N z) (ok : M.Valid x) : N.Valid x ∧ N.used = M.used := by
  induction run with
  | nil => exact ⟨ok,rfl⟩
  | step choice _ ih => exact ih (swap_valid ok choice)

theorem average (ok : M.Valid x) (pos : 0 < M.holes.card)
    (f : Matching I G → ℝ) (B C : ℝ)
    (dom : ∀ N z, Flips x M k N z → C ≤ z + B*f N) :
    C ≤ cost x k M + B * forecast x f k M := by
  induction k generalizing M C with
  | zero =>
    have h := dom _ _ (.nil M)
    simpa [forecast,cost] using h
  | succ k ih =>
    have child (e : G × G) (he : e ∈ events M) :
        C ≤ ((M.path x e.1 e.2).card:ℝ) + cost x k (swap M x e) +
          B*forecast x f k (swap M x e) := by
      have low (N : Matching I G) (z : ℕ) (run : Flips x (swap M x e) k N z) :
          C - (M.path x e.1 e.2).card ≤ z + B*f N := by
        have h := dom _ _ (.step he run)
        rw [Nat.cast_add] at h
        linarith
      have le := ih (swap_valid ok he) (by rwa [swap_size ok he]) _ low
      linarith
    have le := sum_le_sum child
    rw [sum_const,nsmul_eq_mul,mul_comm _ C,sum_add_distrib,← mul_sum] at le
    rw [cost,forecast,← mul_div_assoc,← add_div,le_div_iff₀ (event_pos pos)]
    exact le

theorem flip_work (ok : M.Valid x) (pos : 0 < M.holes.card) (w : ℕ) :
    cost x (steps M.holes.card w) M ≤ (16:ℝ)*Fintype.card G*w := by
  apply (cost_bound ok pos _).trans
  unfold steps
  push_cast
  field_simp
  gcongr
  exact ok.card_used_le

variable [DecidableEq I] {D V : Finset G} {S : Finset I} {L u : ℕ}

theorem successful (ok : M.Valid x) (pos : 0 < M.holes.card) (wp : 0 < w)
    (tail : forecast x (failure x D V S L u M.holes.card w)
      (steps M.holes.card w) M ≤ 1/2) :
    ∃ (N : Matching I G) (z : ℕ), Flips x M (steps M.holes.card w) N z ∧
      Prepared N x D V S L u M.holes.card w ∧ z ≤ 64*Fintype.card G*w := by
  by_contra! h
  let B : ℝ := 64*Fintype.card G*w
  have bp : 0 < B := by unfold B; positivity
  have dom (N : Matching I G) (z : ℕ) (run : Flips x M (steps M.holes.card w) N z) :
      B ≤ z + B * failure x D V S L u M.holes.card w N := by
    unfold failure
    split
    next plan =>
      rw [mul_zero,add_zero]
      unfold B
      exact_mod_cast (h N z run plan).le
    next => rw [mul_one]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have a := average ok pos _ B B dom
  have b := mul_le_mul_of_nonneg_left tail bp.le
  unfold B at a b bp
  linarith only [a,b,bp,flip_work ok pos w]

end ModularGame.Few
