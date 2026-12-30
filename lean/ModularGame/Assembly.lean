import ModularGame.Dense
import ModularGame.Levels
import ModularGame.Fill

/-!
# Assembly and the contract for the small-support subroutine

The statement keeps the trace, allowed work and uncovered count of the
small-support subroutine explicit. The other cases need no such input.
-/
open Finset
noncomputable section
namespace ModularGame

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M N : Matching I G}
  {R : Finset I} {x : I → G} {L t : ℕ}

structure Blender (x : I → G) (L : ℕ) where
  trace : Finset I → Matching I G → ℕ → Prop
  cost : ℕ
  missed : ℕ
  build : ∀ A : Finset I, (A.image x).card < L →
    ∃ (M : Matching I G) (z : ℕ), trace A M z ∧ M.Valid x ∧ M.used ⊆ A ∧
      (A \ M.used).card ≤ missed ∧ z ≤ cost

namespace Assembly

inductive Start (b : Blender x L) (R : Finset I) : Matching I G → ℕ → Prop
  | dense {M : Matching I G} {c z : ℕ} (full : R.card = L^2)
      (run : Dense.Run L x Rᶜ (Matching.empty I G) M c z) : Start b R M z
  | blend {M : Matching I G} {z : ℕ} (few : (Rᶜ.image x).card < L)
      (run : b.trace Rᶜ M z) : Start b R M z

inductive End (x : I → G) (L t : ℕ) : Matching I G → Matching I G → ℕ → Prop
  | empty {M N : Matching I G} {c : ℕ} (none : t = 0)
      (repair : Matching.Exec x M N c) (last : N.pending.card ≤ 1) :
      End x L t M N (M.pending.card + c)
  | sparse {M K N : Matching I G} {c z : ℕ} (pos : 0 < t)
      (repair : Matching.Exec x M K c) (left : K.pending = Levels.pref x t)
      (run : Sparse.Finish L x (Levels.pref x) t K N z) :
      End x L t M N (M.pending.card - t + c + z)

inductive Build (b : Blender x L) : Matching I G → ℕ → Prop
  | small {N : Matching I G} {c : ℕ} (tiny : L^2 < 2)
      (run : Matching.Exec x (Matching.empty I G) N c) :
      Build b N (Fintype.card G + c)
  | large {t c d : ℕ} {M N : Matching I G}
      (reserved : Reserved x L t (Levels.pref x))
      (first : Start b (Levels.pref x t) M c) (last : End x L t M N d) : Build b N (c+d)

def total (b : Blender x L) :=
  8 * Fintype.card G + Dense.totalUnit (Fintype.card G) L + b.cost +
    b.missed * (Fintype.card G + 1) + Sparse.totalUnit (Fintype.card G) L

theorem start (b : Blender x L) (windows : Dense.Windows x L)
    (size : CubeScale (Fintype.card G) L) (two : 2 ≤ L^2)
    (card : Fintype.card I = Fintype.card G)
    (cases : R.card = L^2 ∨ (Rᶜ.image x).card < L) :
    ∃ (M : Matching I G) (z : ℕ), Start b R M z ∧ M.Valid x ∧ R ⊆ M.pending ∧
      M.pending.card - R.card ≤ b.missed ∧
      z ≤ Dense.totalUnit (Fintype.card G) L + b.cost := by
  rcases cases with full | few
  · obtain ⟨M, c, z, run, _, ok, pending, bound⟩ :=
      Dense.realize windows size two card full
    exact ⟨M, z, .dense full run, ok, by rw [pending], by rw [pending]; omega, by omega⟩
  · obtain ⟨M, z, run, ok, used, miss, cost⟩ := b.build Rᶜ few
    have left : R ⊆ M.pending := fun i hi => Matching.mem_pending.mpr
      (fun e => mem_compl.mp (used e) hi)
    have eq : M.pending \ R = Rᶜ \ M.used := by
      ext i
      simp [Matching.mem_pending, and_comm]
    rw [← eq, card_sdiff_of_subset left] at miss
    exact ⟨M, z, .blend few run, ok, left, miss, by omega⟩

theorem finish (b : Blender x L) (size : CubeScale (Fintype.card G) L)
    (card : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (reserved : Reserved x L t (Levels.pref x))
    (ok : M.Valid x) (sub : Levels.pref x t ⊆ M.pending)
    (miss : M.pending.card - (Levels.pref x t).card ≤ b.missed) :
    ∃ (N : Matching I G) (z : ℕ), End x L t M N z ∧
      z ≤ b.missed * (Fintype.card G + 1) + Sparse.totalUnit (Fintype.card G) L ∧
      ∃ p q : I ≃ G, (∀ i, q i - p i = x i) ∧
        ∀ i ∈ N.used, p i = N.src i ∧ q i = N.dest x i := by
  have cnt := reserved.count t le_rfl
  rw [cnt] at miss
  rw [Nat.mul_add, Nat.mul_one]
  by_cases none : t = 0
  · have avail : ∃ (N : Matching I G) (c : ℕ), Matching.Exec x M N c ∧
        N.pending.card ≤ 1 ∧ c ≤ M.pending.card*Fintype.card G := by
      by_cases pos : 0 < M.pending.card
      · obtain ⟨N, c, exe, last, work⟩ := Matching.tail_run ok card pos
        exact ⟨N, c, exe, last.le, work⟩
      exact ⟨M, 0, .nil _, by omega, Nat.zero_le _⟩
    obtain ⟨N, c, exe, last, bound⟩ := avail
    have work := bound.trans (Nat.mul_le_mul_right _ (by omega : M.pending.card ≤ b.missed))
    exact ⟨N, _, .empty none exe last, by omega, (exe.valid ok).finish_le_one card last zero⟩
  · obtain ⟨K, c, repair, left, work⟩ := Matching.fill_until card (by omega) ok sub
    rw [cnt] at work
    have bound := work.trans (Nat.mul_le_mul_right _ miss)
    obtain ⟨N, z, run, cost, _, result⟩ :=
      Sparse.complete size card reserved (by omega) (repair.valid ok) left zero
    exact ⟨N, _, .sparse (by omega) repair left run, by omega, result⟩

/-- Combining the construction stages. Whenever the dense branch is
taken, the blender is unused. The uncovered count in the other branch
is paid for explicitly at n+1 units per repaired insertion. -/
theorem construct (b : Blender x L) (windows : Dense.Windows x L)
    (size : CubeScale (Fintype.card G) L) (card : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) :
    ∃ (N : Matching I G) (z : ℕ), Build b N z ∧ z ≤ total b ∧
      ∃ p q : I ≃ G, (∀ i, q i - p i = x i) ∧
        ∀ i ∈ N.used, p i = N.src i ∧ q i = N.dest x i := by
  by_cases two : 2 ≤ L^2
  · obtain ⟨t, reserved, cases⟩ := Levels.reserve x size.pos
    have cases' : (Levels.pref x t).card = L^2 ∨ ((Levels.pref x t)ᶜ.image x).card < L := by
      rwa [reserved.count t le_rfl]
    obtain ⟨M, c, first, ok, sub, miss, cost⟩ := start b windows size two card cases'
    obtain ⟨N, d, last, work, result⟩ := finish b size card zero reserved ok sub miss
    exact ⟨N, _, .large reserved first last, by unfold total; omega, result⟩
  · have pl := size.pos
    have one : L = 1 := by
      by_contra! h
      have := Nat.pow_le_pow_left (by omega : 2 ≤ L) 2
      omega
    have high := size.high
    rw [one] at high
    have cnt : (Matching.empty I G).pending.card = Fintype.card G := by
      rw [Matching.empty_pending, card_univ, card]
    have ok := Matching.empty_valid x
    obtain ⟨N, c, run, last, work⟩ := Matching.tail_run ok card
      (by rw [cnt]; exact Fintype.card_pos)
    have h := work.trans (Nat.mul_le_mul_right _ (by omega :
      (Matching.empty I G).pending.card ≤ 7))
    exact ⟨N, _, .small (by omega) run, by unfold total; omega,
      (run.valid ok).finish_le_one card last.le zero⟩

end Assembly

theorem cube_scale_exists {n : ℕ} (pn : 0 < n) : ∃ L, CubeScale n L := by
  let S := (range (n+1)).filter (fun k => k^3 ≤ n)
  have one : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa using (show 1 ≤ n from pn)⟩
  let L := S.max' ⟨1,one⟩
  have pos : 0 < L := le_max' S 1 one
  have mem : L ∈ S := max'_mem _ _
  refine ⟨L, pos, (mem_filter.mp mem).2, ?_⟩
  by_contra! h
  have le : L+1 ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) (L+1)).trans h
  have he : L+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
  have : L+1 ≤ L := le_max' S (L+1) he
  omega

end ModularGame
