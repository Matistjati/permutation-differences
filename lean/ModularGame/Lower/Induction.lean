import ModularGame.Lower.Bellman

/-!
# Unconditioning the gap process

The real state and every clean location may depend on the circular order.
After a choice of names, revealing the neighbor separates its uniform
draw from the remaining uniform order. This enables induction without
assuming any additional randomness of the real state.
-/
open Finset ModularGame.Matching Function
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary
open Action Scene

variable {A I : Type*} [DecidableEq A] [Fintype A] [DecidableEq I] {n : ℕ} [NeZero n]
    {R : A → Gap} {S : Finset A} {σ : Equiv.Perm A}
    {x : I → ZMod n} {y : I → Bool} {i e : I} {L : List I} {p : A × A}
    {cheap : Bool} {C : Equiv.Perm A → Scene A I n}

def LowerBound (cheap : Bool) (x : I → ZMod n) (e : I) (L : List I) (S : Finset A)
    (R : A → Gap) :=
  ∀ C : Equiv.Perm A → Scene A I n, (∀ σ ∈ orders S, (C σ).Ready x L S R σ) →
    rate*n*score n S.card ≤
      (𝔼 σ ∈ orders S, net cheap x e L S R (C σ)) + S.card + 2*n

theorem terminal_bound (bal : Balanced n S R y L)
    (stop : S.card ≤ 32768 ∨ score n S.card ≤ 0) : LowerBound cheap x e L S R := by
  intro C ready
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have size := bal.size
  have small := score_small (by exact_mod_cast NeZero.pos n : (1:ℝ) ≤ n)
    (show (1:ℝ) ≤ S.card by exact_mod_cast (show 1 ≤ S.card by omega))
    (stop.imp_left (by exact_mod_cast fun g => g))
  have floor : -(n:ℝ) ≤ 𝔼 σ ∈ orders S, net cheap x e L S R (C σ) := by
    refine le_expect (orders_nonempty _) (fun σ hσ => ?_)
    have q := ready σ hσ
    have le := value_le pn S R
    rw [bal.width] at le
    unfold net
    linarith [eval_nonneg cheap x L (C σ).M,fine_nonneg pn q.sub e L]
  linarith [Nat.cast_nonneg (α:=ℝ) S.card]

/-- Average the inductive bound over the neighbor and use the exact
bijection of orders to put the two terms in a common expectation. -/
theorem reveal_bound {d : Action A} (two : 1 < S.card) (hd : d.lose ∈ S)
    (ih : ∀ j ∈ S.erase d.lose, LowerBound cheap x e L (S.erase d.lose) (updated R d j))
    (ready : ∀ σ ∈ orders S, (C σ).Ready x L (S.erase d.lose) (successor R σ d) (order σ d)) :
    (𝔼 j ∈ S.erase d.lose, benefit n S R d j) + rate*n*score n (S.card-1:ℝ) ≤
      (𝔼 σ ∈ orders S, joint cheap x e L S R σ d (C σ)) + ((S.card:ℝ)-1) + 2*n := by
  have size : ((S.erase d.lose).card:ℝ) = S.card - (1:ℝ) := by
    rw [card_erase_of_mem hd,Nat.cast_sub (by omega),Nat.cast_one]
  let T := S.erase d.lose
  let LHS := rate*n*score n (S.card-1:ℝ)
  let F (σ : Equiv.Perm A) := joint cheap x e L S R σ d (C σ)
  have at_j (j : A) (hj : j ∈ T) :
      benefit n S R d j + LHS ≤
      (𝔼 τ ∈ orders T, F (paste d.front d.lose j τ)) + ((S.card:ℝ)-1) + 2*n := by
    let B (τ : Equiv.Perm A) := C (paste d.front d.lose j τ)
    have step (τ : Equiv.Perm A) (hτ : τ ∈ orders T) : (B τ).Ready x L T (updated R d j) τ := by
      have q := mem_orders.mp hτ
      have current := ready _ (mem_orders.mpr (q.paste hd hj d.front))
      unfold successor order at current
      rw [neighbor_paste q,cut_paste q] at current
      exact current
    have w := ih j hj B step
    rw [size] at w
    have eq : (𝔼 τ ∈ orders T, F (paste d.front d.lose j τ)) =
        𝔼 τ ∈ orders T, (benefit n S R d j + net cheap x e L T (updated R d j) (B τ)) := by
      refine expect_congr rfl fun τ hτ => ?_
      unfold F joint successor
      rw [neighbor_paste (mem_orders.mp hτ)]
    rw [eq,expect_add_distrib,expect_const (orders_nonempty _)]
    dsimp only [T,LHS]
    linarith
  have h := expect_le_expect at_j
  have pos : T.Nonempty := erase_nonempty two hd
  rw [expect_add_distrib,expect_const pos,expect_add_distrib,expect_const pos,
    expect_add_distrib,expect_const pos] at h
  rw [reveal two hd d.front]
  exact h


theorem lower_bound (cheap : Bool) (model : Model x y e) (bal : Balanced n S R y L) :
    LowerBound cheap x e L S R := by
  induction L generalizing S R with
  | nil =>
    apply terminal_bound bal
    left
    have := bal.size
    simp at this
    omega
  | cons i L ih =>
    by_cases stop : S.card ≤ 32768 ∨ score n S.card ≤ 0
    · exact terminal_bound bal stop
    have many : 32768 ≤ S.card := le_of_not_ge (not_or.mp stop).1
    have live : 0 < score n S.card := lt_of_not_ge (not_or.mp stop).2
    have two : 1 < S.card := by omega
    intro C ready
    let D := step R cheap (y i)
    have fit (p : A × A) : Fits R (D p) (y i) p := step_fits _ _ _ _
    have local_bound (p : A × A) (hp : p ∈ S.offDiag) :
        (𝔼 j ∈ S.erase (D p).lose, benefit n S R (D p) j) +
         rate*n*score n (S.card-1:ℝ) ≤
        (𝔼 σ ∈ orders S, bill cheap x e i L S R (C σ) p) + ((S.card:ℝ)-1) + 2*n := by
      have sub (σ : Equiv.Perm A) : ∃ B : Scene A I n, σ ∈ orders S →
          B.Ready x L (S.erase (D p).lose) (successor R σ (D p)) (order σ (D p)) ∧
          joint cheap x e L S R σ (D p) B ≤ bill cheap x e i L S R (C σ) p := by
        by_cases h : σ ∈ orders S
        · obtain ⟨B,hB⟩ := coupled (ready σ h) model (mem_orders.mp h) hp cheap live
          exact ⟨B,fun _ => hB⟩
        · exact ⟨default,fun g => (h g).elim⟩
      choose B good using sub
      have child (j : A) (hj : j ∈ S.erase (D p).lose) :=
        ih (bal.step (fit p) hp hj)
      have next := reveal_bound (C:=B) (d:=D p) two ((fit p).active hp).2.1 child
        (fun σ hσ => (good σ hσ).1)
      exact next.trans (add_le_add_left (add_le_add_left
        (expect_le_expect (fun σ hσ => (good σ hσ).2)) _) _)
    have pair := expect_le_expect local_bound
    have pos := pair_nonempty two
    rw [expect_add_distrib,expect_const pos,expect_add_distrib,expect_const pos,
      expect_add_distrib,expect_const pos,expect_comm S.offDiag (orders S)] at pair
    have pay := expect_le_expect (fun σ hσ => bill_mean (ready σ hσ) cheap e)
    have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have benefit := benefit_average many pn
      (show (total S R:ℝ)=n by exact_mod_cast bal.width) bal.massive D fit
    have log := score_step pn (show 4 ≤ (S.card:ℝ) by exact_mod_cast (show 4≤S.card by omega))
    linarith

end ModularGame.Lower.Binary
