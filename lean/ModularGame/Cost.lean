import ModularGame.Rounds

/-!
# Cost accounting for complete blocks

The charge is an explicit function of the actual block parameters. It
counts a linear scan and a quadratic-in-k table build, one prefix rebuild
and a search per batch, one scan/update per accepted triple, and all path
lookups contributed by the execution trace.
-/

open Finset
noncomputable section
namespace ModularGame

def charge (n k levels d b c : ℕ) :=
  n + k^2 + b * (n + k*levels + k) + d * (k+1) + c

theorem path_le_charge {n k levels d b c : ℕ} : c ≤ charge n k levels d b c :=
  Nat.le_add_left _ _

private theorem charge_le {n m k levels d b c : ℕ} (mn : m ≤ n) (pm : 0 < m)
    (hk : k = blockSize n m) (pk : 0 < k) (cheap : k*levels ≤ 5*n) (dk : d ≤ k)
    (many : b * (k*m) ≤ 1920*n*d) (paths : c ≤ b*n) :
    charge n k levels d b c * m ≤ 20000 * n^2 := by
  have km : k ≤ m := hk ▸ size_le
  have sq : k^2 * m ≤ 4 * n^2 := by rw [hk]; exact size_sq pm
  have bm : b*m ≤ 1920*n := by
    apply Nat.le_of_mul_le_mul_left _ pk
    calc
      _ = b * (k*m) := by ring
      _ ≤ _ := many
      _ ≤ 1920*n*k := Nat.mul_le_mul_left _ dk
      _ = _ := by ring
  have h : n*m ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ mn
  have hg : charge n k levels d b c ≤ n + k^2 + b*(7*n) + k*(2*k) + b*n := by
    unfold charge
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left b (by omega)) _)
      (Nat.mul_le_mul dk (by omega))) paths
  calc
    _ ≤ _ := Nat.mul_le_mul_right m hg
    _ = n*m + 3 * (k^2*m) + 8 * n * (b*m) := by ring
    _ ≤ n^2 + 3 * (4*n^2) + 8 * n * (1920*n) :=
      Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul_left _ sq)) (Nat.mul_le_mul_left _ bm)
    _ = 15373*n^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I] [Fintype I]
  {m k : ℕ} {x : I → G} {w : Window x m k} {M N : Matching I G}
  {C : Finset I} {P : Finset G} {d b c : ℕ}

/-- Summing all charges of one complete block against the potential drop. -/
theorem Rounds.block (r : Rounds w M C P N d b c) (ok : M.Valid x)
    (mn : m ≤ Fintype.card G) (start : M.pending.card = m) (three : 3 ≤ m)
    (hk : k = blockSize (Fintype.card G) m)
    (hc : C ⊆ M.pending) (hp : P ⊆ M.holes) (cc : C.card = k) (cp : P.card = k)
    (fit : w.Fits C P) :
    Matching.Exec x M N c ∧ N.pending.card < m ∧ m ≤ 2*N.pending.card ∧
      (charge (Fintype.card G) k w.levels d b c : ℝ) ≤
        320000 * (potential (Fintype.card G) m - potential (Fintype.card G) N.pending.card) := by
  have two : 2 ≤ k := hk ▸ size_two mn three
  have pk : 0 < k := by omega
  have pm : 0 < m := by omega
  have km : k ≤ m := hk ▸ size_le
  obtain ⟨up, low⟩ := r.progress two
  obtain ⟨exe, pend, paths⟩ := r.sound ok hc hp
  have many := r.batches fit pk (by omega) cc.le
  have bound := charge_le mn pm hk pk w.cheap (by omega) many paths
  refine ⟨exe, by omega, by omega, ?_⟩
  have drop := potential_step (n := Fintype.card G) (d := d) pm
    (by omega) (by omega) (by omega)
  rw [show m-d = N.pending.card by omega] at drop
  have h : (charge (Fintype.card G) k w.levels d b c : ℝ) ≤
      20000 * ((Fintype.card G : ℝ)^2 / m) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (m : ℝ))]
    exact_mod_cast bound
  linarith

end ModularGame
