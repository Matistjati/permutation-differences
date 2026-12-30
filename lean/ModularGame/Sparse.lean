import ModularGame.SparseStage

/-!
# Completing a reserved prefix with bounded multiplicities
-/
open Finset
noncomputable section
namespace ModularGame

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M N : Matching I G}
  {R : ℕ → Finset I} {x : I → G} {m L t : ℕ}

/-- The ordering is specified by its nested prefix sets. -/
structure Reserved (x : I → G) (L t : ℕ) (R : ℕ → Finset I) : Prop where
  high : t ≤ L^2
  nested : ∀ i j, i ≤ j → j ≤ t → R i ⊆ R j
  count : ∀ i, i ≤ t → (R i).card = i
  cap : ∀ i, i ≤ t → ∀ z, freq (R i) x z ≤ quota i L

namespace Sparse

inductive Finish (L : ℕ) (x : I → G) (R : ℕ → Finset I) :
    ℕ → Matching I G → Matching I G → ℕ → Prop
  | tail {m c : ℕ} {M N : Matching I G} (small : m < 32 ∨ m < L)
      (exe : Matching.Exec x M N c) (last : N.pending.card = 1) :
      Finish L x R m M N (Fintype.card G + m + c)
  | step {m c d : ℕ} {M K N : Matching I G} (wide : 32 ≤ m) (lo : L ≤ m)
      (run : Stage m L x (R m \ R (m-m/16)) M K c)
      (rest : Finish L x R (m-m/16) K N d) : Finish L x R m M N (c+d)

def totalUnit (n L : ℕ) := 64*(Nat.log 2 n + 1)*stageUnit n L + 34*n*L

theorem finish_from (size : CubeScale (Fintype.card G) L)
    (card : Fintype.card I = Fintype.card G) (reserved : Reserved x L t R)
    {m : ℕ} {M : Matching I G} (pos : 0 < m) (small : m ≤ t)
    (ok : M.Valid x) (pend : M.pending = R m) :
    ∃ (N : Matching I G) (z : ℕ), Finish L x R m M N z ∧ N.Valid x ∧ N.pending.card = 1 ∧
      z ≤ rank 32 m * stageUnit (Fintype.card G) L + 34*Fintype.card G*L := by
  have start : M.pending.card = m := by rw [pend, reserved.count m small]
  have hi := small.trans reserved.high
  by_cases terminal : m < 32 ∨ m < L
  · obtain ⟨N, c, e, last, work⟩ := Matching.tail_run ok card (by omega)
    rw [start] at work
    have pl := size.pos
    have mn := hi.trans size.small
    have bound : c ≤ 32*(Fintype.card G*L) :=
      work.trans ((Nat.mul_le_mul_right _ (by omega : m ≤ 32*L)).trans (le_of_eq (by ring)))
    have hn : Fintype.card G ≤ Fintype.card G*L := Nat.le_mul_of_pos_right _ pl
    refine ⟨N, _, .tail terminal e last, e.valid ok, last, ?_⟩
    rw [mul_assoc 34]
    omega
  have wide : 32 ≤ m := by omega
  have lo : L ≤ m := by omega
  have sub : R (m-m/16) ⊆ M.pending := by
    rw [pend]
    exact reserved.nested _ _ (by omega) small
  have keep := reserved.count (m-m/16) (by omega)
  obtain ⟨K, c, run, next, left, charge⟩ := stage size lo hi wide card ok start sub keep
    (by rw [pend]; exact reserved.cap _ small)
  rw [pend] at run
  obtain ⟨N, z, rest, done, last, cost⟩ :=
    finish_from size card reserved (by omega) (by omega) next left
  have drop := rank_decrease (by decide : 0 < 32) pos (Nat.sub_le m (m/16)) (by omega)
  refine ⟨N, _, .step wide lo run rest, done, last, ?_⟩
  have h := Nat.mul_le_mul_right (stageUnit (Fintype.card G) L)
    (show rank 32 (m-m/16)+1 ≤ rank 32 m from drop)
  rw [Nat.succ_mul] at h
  omega
termination_by m
decreasing_by omega

/-- All sparse stages together, including the forced final position. The
charge is bounded by an explicit constant times nL(1+log₂ n)². -/
theorem complete (size : CubeScale (Fintype.card G) L)
    (card : Fintype.card I = Fintype.card G) (reserved : Reserved x L t R)
    (pos : 0 < t) (ok : M.Valid x) (pend : M.pending = R t) (zero : ∑ i, x i = 0) :
    ∃ (N : Matching I G) (z : ℕ), Finish L x R t M N z ∧
      z ≤ totalUnit (Fintype.card G) L ∧ N.pending.card = 1 ∧
      ∃ p q : I ≃ G, (∀ i, q i - p i = x i) ∧
        ∀ i ∈ N.used, p i = N.src i ∧ q i = N.dest x i := by
  obtain ⟨N, z, run, good, last, charge⟩ := finish_from size card reserved pos le_rfl ok pend
  obtain ⟨i, hi⟩ := card_eq_one.mp last
  have bound := rank_bound (by decide : 0 < 32) (reserved.high.trans size.small)
  exact ⟨N, z, run, charge.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _),
    last, good.finish card hi zero⟩

end Sparse
end ModularGame
