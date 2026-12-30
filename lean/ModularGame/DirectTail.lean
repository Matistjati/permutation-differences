import ModularGame.DirectBatch

/-!
# Progress probability for the direct case

Choose any fixed subset of Q available values before randomizing the
holes. The only required good events are a bound on the peak number
of representations and the Fourier estimate.
-/
open Finset
noncomputable section
namespace ModularGame.Direct
open Endpoints Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {D : Finset G} {r K A b Q : ℕ} {a θ : ℝ} {M : Matching I G}
  {x : I → G} {S : Finset I}

open scoped Classical in
def failure (M : Matching I G) (x : I → G) (D : Finset G) (S : Finset I)
    (K r b : ℕ) : ℝ := if Advance M x D S K r b then 0 else 1

theorem bad_components (ok : M.Valid x) (two : 2 ≤ M.holes.card) (dp : 0 < D.card)
    (dis : Disjoint M.used S) (room : Supplied x D S) (sq : θ^2 ≤ A)
    (rp : 0 < r)
    (rate : Enough (Fintype.card G) M.holes.card (max D.card M.holes.card) A r) (K b : ℕ) :
    failure M x D S K r b ≤ high M.holes D K + Append.atypical M.holes θ := by
  classical
  unfold failure high Append.atypical
  split_ifs <;> norm_num
  rename_i bad small spectral
  push Not at spectral
  have flat (χ : AddChar G ℂ) (ne : χ ≠ 0) : ‖spectrum M.holes χ‖^2 ≤ A :=
    (pow_le_pow_left₀ (norm_nonneg _) (spectral χ ne).le 2).trans sq
  exact (bad (progress ok two dp dis room small flat rp rate b)).elim

def totalError (n m d K steps : ℕ) (a : ℝ) :=
  n * Flow.errorRate n m steps d K + 4*(n:ℝ)*Real.exp (-(a^2)/(18*m))

theorem direct_tail (ok : M.Valid x) (two : 2 ≤ M.holes.card)
    (dp : 0 < D.card) (dis : Disjoint M.used S) (room : Supplied x D S)
    (rp : 0 < r) (ap : 0 ≤ a) (K b steps : ℕ)
    (sq : (2*(bias M.holes.card steps + a))^2 ≤ A)
    (rate : Enough (Fintype.card G) M.holes.card (max D.card M.holes.card) A r) :
    forecast x (fun N => failure N x D S K r b) steps M ≤
      totalError (Fintype.card G) M.holes.card D.card K steps a := by
  have pos : 0 < M.holes.card := by omega
  let θ := 2*(bias M.holes.card steps + a)
  have dom (N : Matching I G) (valid : N.Valid x) (eq : N.used = M.used) :
      failure N x D S K r b ≤ high N.holes D K + Append.atypical N.holes θ := by
    have size : N.holes.card = M.holes.card := by rw [valid.card_holes,eq,ok.card_holes]
    exact bad_components valid (by rwa [size]) dp (by rwa [eq]) room sq rp (by rwa [size]) K b
  apply (Append.compare_used ok dom steps).trans
  rw [forecast_add]
  exact add_le_add (high_tail ok pos dp K steps) (spectral_tail ok pos steps ap)

theorem subset_tail (qp : 0 < Q) (qd : Q ≤ D.card) :
    ∃ V ⊆ D, V.card = Q ∧
    ∀ (x : I → G) (M : Matching I G) (S : Finset I) (K b steps : ℕ),
      M.Valid x → 2 ≤ M.holes.card → Disjoint M.used S → Supplied x D S →
      0 < r → 0 ≤ a → (2*(bias M.holes.card steps + a))^2 ≤ A →
      Enough (Fintype.card G) M.holes.card (max Q M.holes.card) A r →
      forecast x (fun N => failure N x V S K r b) steps M ≤
        totalError (Fintype.card G) M.holes.card Q K steps a := by
  obtain ⟨V,sub,sz⟩ := exists_subset_card_eq qd
  refine ⟨V,sub,sz,?_⟩
  intro x M S K b steps ok two dis room rp ap sq rate
  rw [← sz] at rate qp ⊢
  exact direct_tail ok two qp dis (fun d hd => room d (sub hd)) rp ap K b steps sq rate

end ModularGame.Direct
