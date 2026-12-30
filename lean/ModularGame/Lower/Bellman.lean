import ModularGame.Lower.Noise

/-!
# One Bellman step with uniform ordered pairs

The binary process uses an unrevealed circular order. The real process
may depend arbitrarily on that order. The one-step comparison averages
only the fresh pair, for each fixed current order.
-/
open Finset ModularGame.Matching Function
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary
open Action Scene

variable {A I : Type*} [DecidableEq A] [DecidableEq I] {n : ℕ} [NeZero n]
    {R : A → Gap} {S : Finset A} {σ : Equiv.Perm A}
    {x : I → ZMod n} {y : I → Bool} {i e : I} {L : List I} {p : A × A}
    {cheap : Bool} {C : Scene A I n}

def supply (y : I → Bool) (v : Bool) : List I → ℕ
  | [] => 0
  | i::L => (if v=y i then 0 else 1) + supply y v L

omit [DecidableEq I] in
theorem supply_le (y : I → Bool) (v : Bool) (L : List I) :
    supply y v L ≤ L.length := by
  induction L with
  | nil => simp [supply]
  | cons i L ih => rw [supply,List.length_cons]; split <;> omega

/-- Each type has at least (n−4)/2 occurrences in the given order plus
the current records. -/
structure Balanced (n : ℕ) (S : Finset A) (R : A → Gap) (y : I → Bool) (L : List I) : Prop where
  size : L.length+1 = S.card
  width : total S R = n
  many : ∀ v, n ≤ 2*(mass S R v + supply y v L)+4

omit [DecidableEq A] [DecidableEq I] [NeZero n] in
theorem Balanced.massive (h : Balanced n S R y L)
    (late : 8*(S.card:ℝ) ≤ n) (v : Bool) : (n:ℝ) ≤ 4*(mass S R v:ℝ) := by
  have bound : 8*S.card ≤ n := by exact_mod_cast late
  have a := h.size
  have b := h.many v
  have c := supply_le y v L
  exact_mod_cast (show n ≤ 4*mass S R v by omega)

omit [DecidableEq I] [NeZero n] in
theorem Balanced.step {d : Action A} {j : A} (h : Balanced n S R y (i::L))
    (fit : Fits R d (y i) p) (hp : p ∈ S.offDiag) (hj : j ∈ S.erase d.lose) :
    Balanced n (S.erase d.lose) (updated R d j) y L := by
  refine ⟨?_,(update_total fit hp hj).trans h.width,?_⟩
  · have s := h.size
    rw [List.length_cons] at s
    rw [card_erase_of_mem (fit.active hp).2.1]
    omega
  · intro v
    rw [update_mass fit hp hj]
    have q := h.many v
    rw [supply] at q
    omega

def net (cheap : Bool) (x : I → ZMod n) (e : I) (L : List I)
    (S : Finset A) (R : A → Gap) (C : Scene A I n) :=
  2*eval cheap x L C.M + fine n S.card C.K e L - value n S R

/-- Realized comparison including all three potentials. -/
def joint (cheap : Bool) (x : I → ZMod n) (e : I) (L : List I) (S : Finset A)
    (R : A → Gap) (σ : Equiv.Perm A) (d : Action A) (B : Scene A I n) :=
  benefit n S R d (neighbor d.front d.lose σ) +
  net cheap x e L (S.erase d.lose) (successor R σ d) B

def bill (cheap : Bool) (x : I → ZMod n) (e i : I) (L : List I) (S : Finset A)
    (R : A → Gap) (C : Scene A I n) (p : A × A) :=
  2*((charge cheap C.M x i (pairAt C.J p):ℝ) +
    eval cheap x L (after cheap C.M x i (pairAt C.J p))) +
    risk n S.card C.K e (i::L) p - value n S R

theorem bill_mean (q : C.Ready x (i::L) S R σ) (cheap : Bool) (e : I) :
    (𝔼 p ∈ S.offDiag, bill cheap x e i L S R C p) ≤ net cheap x e (i::L) S R C := by
  have two : 1 < S.card := q.count.symm ▸ q.fixed.two
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  unfold bill net
  rw [eval,← pair_average q.bij,expect_sub_distrib,expect_const (pair_nonempty two),
    expect_add_distrib,← mul_expect]
  exact sub_le_sub (add_le_add_right (risk_mean q.sub two pn _ _) _) le_rfl

theorem coupled (q : C.Ready x (i::L) S R σ) (model : Model x y e)
    (circle : Circle S σ) (hp : p ∈ S.offDiag) (cheap : Bool)
    (active : 0 < score n S.card) :
    let d := step R cheap (y i) p
    ∃ B : Scene A I n, B.Ready x L (S.erase d.lose) (successor R σ d) (order σ d) ∧
        joint cheap x e L S R σ d B ≤ bill cheap x e i L S R C p := by
  let d := step R cheap (y i) p
  obtain ⟨B,h,ready,counts,equal⟩ := q.advance model circle hp cheap
  refine ⟨B,ready,?_⟩
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have m : 1 < S.card := q.count.symm ▸ q.fixed.two
  have pm : 1 < (S.card:ℝ) := by exact_mod_cast m
  have fit : Fits R d (y i) p := step_fits _ _ _ _
  have sub : ((S.erase d.lose).card:ℝ) = S.card - (1:ℝ) := by
    rw [card_erase_of_mem (fit.active hp).2.1,Nat.cast_sub (by omega),Nat.cast_one]
  have z : 2*clipped (cap n S.card) R d ≤ 4*cap n S.card := by
    unfold clipped
    linarith [min_le_right (work R d:ℝ) (2*cap n S.card)]
  have ok : ¬fault C.K e i p → (charge cheap C.M x i (pairAt C.J p):ℝ) ≥
      clipped (cap n S.card) R d := by
    intro g
    rw [equal g]
    exact min_le_left _ _
  have noise := point_noise pn pm active (List.nodup_cons.mp q.fixed.nodup).1 counts
    ok z (Nat.cast_nonneg _)
  change joint cheap x e L S R σ d B ≤ _
  unfold joint benefit net bill successor
  rw [h,sub]
  linarith

end ModularGame.Lower.Binary
