import ModularGame.Expected.Process

/-!
# An unconditional expected charge at the fourth-root scale

For every zero-sum instance of order n, any L with n ≤ L⁴ and
any w ≥ 16 with n < 2^w, the process has limiting success one.
Its limiting expected charge is at most 2^75 n L w^6.
-/
open Finset Filter
noncomputable section
namespace ModularGame

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {w L : ℕ}

theorem expected_abelian (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (hi : Fintype.card G ≤ L^4) (big : Fintype.card G < 2^w) (lo : 16 ≤ w) :
    ∃ (a b : I ≃ G) (c : ℝ) (cost done : ℕ → ℝ),
      Expected.Run x L w a b c cost done ∧ (∀ i, x i = a i + b i) ∧
      Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
      c ≤ (↑(2^75*Fintype.card G*L*w^6:ℕ):ℝ) := by
  have lp : 0 < L := Nat.pos_of_ne_zero (by intro eq; simp [eq] at hi)
  obtain ⟨a,b,c,cost,done,run⟩ := Expected.run_exists size zero hi big lo
  have lim := run.tends size
  exact ⟨a,b,c,cost,done,run,run.result,lim.1,lim.2,run.bound size lp big lo⟩

theorem expected_cyclic {n : ℕ} [NeZero n] {x : Fin n → ZMod n}
    (zero : ∑ i, x i = 0) (hi : n ≤ L^4) (big : n < 2^w) (lo : 16 ≤ w) :
    ∃ (a b : Fin n ≃ ZMod n) (c : ℝ) (cost done : ℕ → ℝ),
      Expected.Run x L w a b c cost done ∧ (∀ i, x i = a i + b i) ∧
      Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
      c ≤ (↑(2^75*n*L*w^6:ℕ):ℝ) := by
  simpa only [ZMod.card] using expected_abelian
    (by rw [Fintype.card_fin,ZMod.card]) zero (L:=L) (w:=w)
    (by rwa [ZMod.card]) (by rwa [ZMod.card]) lo

end ModularGame
