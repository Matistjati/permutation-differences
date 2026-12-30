import ModularGame.Cost

/-!
# The complete deterministic schedule

The two numerical annotations count the total successful predecessor
lookups and the full charge, respectively. All bounds apply to every scan
order and every eligible pair selected at a scan step.
-/
open Finset
noncomputable section
namespace ModularGame
variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I] [Fintype I]

inductive Schedule (x : I → G) : Matching I G → Matching I G → ℕ → ℕ → Prop
  | tail {M N : Matching I G} {c : ℕ}
      (small : M.pending.card ≤ 2 ∨ M.pending.card ≤ (Fintype.card G).sqrt)
      (exe : Matching.Exec x M N c) (last : N.pending.card = 1) :
      Schedule x M N c (Fintype.card G + M.pending.card + c)
  | block {M N L : Matching I G} {m k : ℕ} {w : Window x m k} {C : Finset I} {P : Finset G}
      {d b c l z : ℕ}
      (start : M.pending.card = m) (three : 3 ≤ m) (large : (Fintype.card G).sqrt < m)
      (hk : k = blockSize (Fintype.card G) m)
      (hc : C ⊆ M.pending) (hp : P ⊆ M.holes) (cc : C.card = k) (cp : P.card = k)
      (fit : w.Fits C P) (run : Rounds w M C P N d b c)
      (rest : Schedule x N L l z) :
      Schedule x M L (c+l) (charge (Fintype.card G) k w.levels d b c + z)

/-- The only place that depends on a group-specific choice of windows. -/
def HasWindows (x : I → G) : Prop :=
  ∀ (M : Matching I G) (m k : ℕ), M.Valid x → M.pending.card = m → 3 ≤ m →
    (Fintype.card G).sqrt < m → k = blockSize (Fintype.card G) m →
    ∃ C ⊆ M.pending, ∃ P ⊆ M.holes, C.card = k ∧ P.card = k ∧
      ∃ w : Window x m k, w.Fits C P

variable {x : I → G} {M N : Matching I G} {c z : ℕ}

theorem cyclic_windows {n : ℕ} [NeZero n] (x : I → ZMod n)
    (card : Fintype.card I = n) : HasWindows x := by
  intro M m k ok cs three _ hk
  have hc : Fintype.card I = Fintype.card (ZMod n) := by rw [card, ZMod.card]
  have ch : M.holes.card = m := (ok.pending_holes hc).symm.trans cs
  rw [ZMod.card] at hk
  exact cyclic_window x M.pending M.holes cs ch three hk

theorem schedule_exists (windows : HasWindows x) (card : Fintype.card I = Fintype.card G)
    {M : Matching I G} (ok : M.Valid x) (pos : 0 < M.pending.card) :
    ∃ N c z, Schedule x M N c z := by
  by_cases small : M.pending.card ≤ 2 ∨ M.pending.card ≤ (Fintype.card G).sqrt
  · obtain ⟨N, c, exe, last, _⟩ := Matching.tail_run ok card pos
    exact ⟨N, c, _, .tail small exe last⟩
  have three : 3 ≤ M.pending.card := by omega
  have large : (Fintype.card G).sqrt < M.pending.card := by omega
  have mn : M.pending.card ≤ Fintype.card G := (card_le_univ _).trans card.le
  let k := blockSize (Fintype.card G) M.pending.card
  have pk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (size_two mn three)
  obtain ⟨C, hc, P, hp, cc, cp, w, fit⟩ := windows M _ k ok rfl three large rfl
  obtain ⟨N, d, b, c, run⟩ := rounds_exist M fit pos pk (by omega) cc.le
  obtain ⟨exe, shrink, half, _⟩ := run.block ok mn rfl three rfl hc hp cc cp fit
  obtain ⟨L, l, z, rest⟩ := schedule_exists windows card (exe.valid ok) (by omega)
  exact ⟨L, _, _, .block rfl three large rfl hc hp cc cp fit run rest⟩
termination_by M.pending.card
decreasing_by exact shrink

private theorem tail_bound {n m c : ℕ} (pn : 0 < n) (mn : m ≤ n)
    (small : m ≤ 2 ∨ m ≤ n.sqrt) (cost : c ≤ m*n) :
    ((n+m+c : ℕ) : ℝ) ≤ 4 * (n : ℝ) * √(n : ℝ) := by
  have hs : 1 ≤ √(n : ℝ) := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast pn)
  have sm : (m : ℝ) ≤ 2 * √(n : ℝ) := by
    rcases small with he | he
    · have h : (m : ℝ) ≤ 2 := by exact_mod_cast he
      linarith
    · have h : (n.sqrt : ℝ) ≤ √(n : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        rw [sq]
        exact_mod_cast Nat.sqrt_le n
      exact (Nat.cast_le.mpr he).trans (by linarith)
  have h1 := mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)
  have h3 : (c : ℝ) ≤ (m : ℝ)*n := by exact_mod_cast cost
  push_cast
  linarith [(Nat.cast_le.mpr mn : (m : ℝ) ≤ n)]

/-- Telescoping the potential gives a bound uniform in every admissible
choice once the last block ends at or above half the cutoff. -/
theorem Schedule.bound (s : Schedule x M N c z) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) (pos : 0 < M.pending.card)
    (lo : √(Fintype.card G : ℝ) ≤ 2 * (M.pending.card : ℝ)) :
    Matching.Exec x M N c ∧ N.pending.card = 1 ∧ c ≤ z ∧
      (z : ℝ) ≤ 320000 * potential (Fintype.card G) M.pending.card +
        640004 * (Fintype.card G : ℝ) * √(Fintype.card G : ℝ) := by
  induction s with
  | @tail M N c small exe last =>
    refine ⟨exe, last, by omega, ?_⟩
    have mn := (card_le_univ M.pending).trans card.le
    have used : M.pending.card + M.used.card = Fintype.card G := by
      rw [Matching.pending, card_compl, Nat.sub_add_cancel (card_le_univ _), card]
    have hc : c ≤ M.pending.card * Fintype.card G := by
      have h := exe.cost_le ok
      have he := Nat.mul_le_mul_right (Fintype.card G)
        (((card_le_univ N.used).trans card.le).trans used.ge)
      rw [add_mul] at he
      omega
    linarith [tail_bound Fintype.card_pos mn small hc, potential_lower pos lo]
  | @block M N L m k w C P d b c l z start three large hk hc hp cc cp fit run _ ih =>
    have mn : m ≤ Fintype.card G := start.ge.trans ((card_le_univ M.pending).trans card.le)
    obtain ⟨exe, _, half, work⟩ := run.block ok mn start three hk hc hp cc cp fit
    have lo' : √(Fintype.card G : ℝ) ≤ 2 * (N.pending.card : ℝ) :=
      (sqrt_min large).trans (by exact_mod_cast half)
    obtain ⟨rest, last, le, bound⟩ := ih (exe.valid ok) (by omega) lo'
    refine ⟨exe.trans rest, last, Nat.add_le_add path_le_charge le, ?_⟩
    rw [Nat.cast_add, start]
    linarith


/-- The uniform deterministic bound, starting with the empty matching. -/
theorem Schedule.initial (s : Schedule x (Matching.empty I G) N c z)
    (card : Fintype.card I = Fintype.card G) :
    Matching.Exec x (Matching.empty I G) N c ∧ N.pending.card = 1 ∧ c ≤ z ∧
      (z : ℝ) ≤ 960004 * (Fintype.card G : ℝ) * √(Fintype.card G : ℝ) := by
  have cnt : (Matching.empty I G).pending.card = Fintype.card G := by
    rw [Matching.empty_pending, card_univ, card]
  have pos : 0 < (Matching.empty I G).pending.card := by rw [cnt]; exact Fintype.card_pos
  have h : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have lo : √(Fintype.card G : ℝ) ≤ 2 * ((Matching.empty I G).pending.card : ℝ) := by
    rw [cnt, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  obtain ⟨e, last, le, bound⟩ := s.bound (Matching.empty_valid x) card pos lo
  exact ⟨e, last, le, by linarith [potential_upper cnt.le]⟩

/-- All assignments made by the trace are retained when completing the
last pair. In particular b is the negation of the starting permutation. -/
theorem Schedule.complete (s : Schedule x (Matching.empty I G) N c z)
    (card : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    ∃ a b : I ≃ G, (∀ i, x i = a i + b i) ∧
      ∀ i ∈ N.used, a i = N.dest x i ∧ b i = -N.src i := by
  obtain ⟨e, last, _, _⟩ := s.initial card
  obtain ⟨i, hi⟩ := card_eq_one.mp last
  obtain ⟨p, q, good, keep⟩ := (e.valid (Matching.empty_valid x)).finish card hi zero
  refine ⟨q, p.trans (Equiv.neg G), ?_, ?_⟩
  · intro j
    change x j = q j + -p j
    rw [← sub_eq_add_neg, good]
  · intro j hj
    exact ⟨(keep j hj).2, congrArg Neg.neg (keep j hj).1⟩

/-- A scheduled witness with a proved charge for every cyclic order.
The existential quantifiers expose the intermediate matching so that the
connection between charged path work and the output can be checked. -/
theorem deterministic_bound {n : ℕ} [NeZero n] (x : Fin n → ZMod n) (zero : ∑ i, x i = 0) :
    ∃ N c z, Schedule x (Matching.empty (Fin n) (ZMod n)) N c z ∧
      Matching.Exec x (Matching.empty (Fin n) (ZMod n)) N c ∧
      N.pending.card = 1 ∧ c ≤ z ∧ (z : ℝ) ≤ 960004 * (n : ℝ) * √(n : ℝ) ∧
      ∃ a b : Fin n ≃ ZMod n, (∀ i, x i = a i + b i) ∧
        ∀ i ∈ N.used, a i = N.dest x i ∧ b i = -N.src i := by
  have card : Fintype.card (Fin n) = Fintype.card (ZMod n) := by
    rw [Fintype.card_fin, ZMod.card]
  have pos : 0 < (Matching.empty (Fin n) (ZMod n)).pending.card := by
    rw [Matching.empty_pending, card_univ, Fintype.card_fin]
    exact NeZero.pos n
  obtain ⟨N, c, z, s⟩ := schedule_exists (cyclic_windows x (Fintype.card_fin n)) card
    (Matching.empty_valid x) pos
  obtain ⟨e, last, le, h⟩ := s.initial card
  exact ⟨N, c, z, s, e, last, le, by rwa [ZMod.card] at h, s.complete card zero⟩

end ModularGame
