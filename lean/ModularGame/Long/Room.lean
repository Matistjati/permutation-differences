import ModularGame.Long.Cull

/-!
# Shared size inequalities before pruning
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Smooth

structure Room (t : Params) (m z Q j s : ℕ) (V E : ℝ) : Prop where
  size : t.N = m*Q
  marks : j+s+2 ≤ t.b
  tags : j+4 ≤ t.c
  prune : 64*(m*V) ≤ (t.N:ℝ)^2
  pairs : 4*(V*t.K) ≤ z*((t.p:ℝ)*(t.N*m))
  terminal : 8*E ≤ (t.B:ℝ)*t.N

variable {I G J A : Type*} [DecidableEq G] [Fintype G] [Fintype J] [DecidableEq A]
  {Z H : Finset G} {Q j s ℓ : ℕ} {t : Params}
  {P : Series I G J A ℓ} {V E : ℝ}

theorem Room.enough (a : Room t H.card Z.card Q j s V E)
    (many : H.card*Q ≤ 4*Fintype.card J) (bound : Fintype.card J ≤ H.card*Q)
    (short : ∀ i, (P.seen i).card + 1 ≤ j+s+2)
    (cap : ∀ v, (crowd P.tags v).card ≤ t.d)
    (small : ∀ i, (P.tags i).card + 1 ≤ j+4)
    (vol : (volume P.seen:ℝ) ≤ V)
    (pre : quad (fun w => (Append.load P.base w:ℝ)) ≤ E) : P.Enough t H Z := by
  refine ⟨a.size.trans_le many,bound.trans_eq a.size.symm,?_,?_,
    fun i => (short i).trans a.marks,cap,fun i => (small i).trans a.tags,?_⟩
  · have le : 64*(H.card*(volume P.seen:ℝ)) ≤ (t.N:ℝ)^2 := by
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vol
        (Nat.cast_nonneg _)) (by norm_num)).trans a.prune
    exact_mod_cast le
  · have le : 4*((volume P.seen:ℝ)*t.K) ≤ Z.card*((t.p:ℝ)*(t.N*H.card)) := by
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right vol
        (Nat.cast_nonneg _)) (by norm_num)).trans a.pairs
    exact_mod_cast le
  exact (mul_le_mul_of_nonneg_left pre (by norm_num)).trans a.terminal

end ModularGame.Long
