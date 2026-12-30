import ModularGame.Support.Sampling
import ModularGame.SampleCollision

/-!
# Continuations through finite experiments

A positive expectation of mass p is evaluated only on successful
outcomes. We track its constants, monotonicity on the genuine
support and continuity under pointwise limits on that support.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support

structure Moment {A : Type*} (valid : A → Prop) (p : ℝ) (eval : (A → ℝ) → ℝ) : Prop where
  constant : ∀ c, eval (fun _ => c) = p*c
  mono : ∀ {u v}, (∀ a, valid a → u a ≤ v a) → eval u ≤ eval v
  plus : ∀ u v, eval (fun a => u a + v a) = eval u + eval v
  scale : ∀ c u, eval (fun a => c * u a) = c * eval u
  tends : ∀ {u : ℕ → A → ℝ} {v}, (∀ a, valid a → Tendsto (fun t => u t a) atTop (nhds (v a))) →
    Tendsto (fun t => eval (u t)) atTop (nhds (eval v))

variable {A J : Type*} {valid : A → Prop} {p : ℝ} {eval : (A → ℝ) → ℝ}

theorem Moment.zero (valid : A → Prop) : Moment valid 0 (fun _ => 0) :=
  ⟨fun _ => by simp,fun _ => le_rfl,fun _ _ => by simp,fun _ _ => by simp,
    fun _ => tendsto_const_nhds⟩

theorem Moment.point {a : A} (ha : valid a) : Moment valid 1 (fun u => u a) :=
  ⟨fun _ => by simp,fun le => le a ha,fun _ _ => rfl,fun _ _ => rfl,fun h => h a ha⟩

theorem Moment.event {a : A} (P : Prop) [Decidable P] (ha : P → valid a) :
    Moment valid (if P then 1 else 0) (fun u => if P then u a else 0) := by
  by_cases h : P
  · simpa [h] using point (ha h)
  simpa [h] using zero valid

theorem Moment.sum (S : Finset J) {p : J → ℝ} {eval : J → (A → ℝ) → ℝ}
    (h : ∀ j ∈ S, Moment valid (p j) (eval j)) :
    Moment valid (∑ j ∈ S, p j) (fun u => ∑ j ∈ S, eval j u) := by
  constructor
  · intro c
    rw [sum_mul]
    exact sum_congr rfl fun j hj => (h j hj).constant c
  · intro u v le
    exact sum_le_sum fun j hj => (h j hj).mono le
  · intro u v
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => (h j hj).plus u v
  · intro c u
    rw [mul_sum]
    exact sum_congr rfl fun j hj => (h j hj).scale c u
  intro u v lim
  exact tendsto_finsetSum S (fun j hj => (h j hj).tends lim)

theorem Moment.div (h : Moment valid p eval) {a : ℝ} (nn : 0 ≤ a) :
    Moment valid (p/a) (fun u => eval u / a) := by
  constructor
  · intro c
    rw [h.constant,div_mul_eq_mul_div]
  · intro u v le
    exact div_le_div_of_nonneg_right (h.mono le) nn
  · intro u v
    rw [h.plus,add_div]
  · intro c u
    rw [h.scale,mul_div_assoc]
  intro u v lim
  exact (h.tends lim).div_const _

theorem Moment.avg [Fintype J] {p : J → ℝ} {eval : J → (A → ℝ) → ℝ}
    (h : ∀ j, Moment valid (p j) (eval j)) :
    Moment valid (Samples.avg p) (fun u => Samples.avg (fun j => eval j u)) :=
  (sum univ (fun j _ => h j)).div (Nat.cast_nonneg _)

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  {M : Matching I G} {x : I → G} {Z X : Finset I} {m d : ℕ} {a : Law I G} {c : ℝ}

theorem Moment.forecast (ok : M.Valid x) (j : ℕ)
    {p : Matching I G → ℝ} {eval : Matching I G → (A → ℝ) → ℝ}
    (h : ∀ N, N.Valid x → N.used = M.used → Moment valid (p N) (eval N)) :
    Moment valid (Mixing.forecast x p j M)
      (fun u => Mixing.forecast x (fun N => eval N u) j M) := by
  induction j generalizing M with
  | zero => exact h M ok rfl
  | succ j ih =>
    simp only [Mixing.forecast]
    exact (sum (Mixing.events M) (p:=fun e => Mixing.forecast x p j (Mixing.swap M x e))
      (eval:=fun e u => Mixing.forecast x (fun N => eval N u) j (Mixing.swap M x e))
      (fun _ he => ih (Mixing.swap_valid ok he) h)).div (Nat.cast_nonneg _)

variable [DecidableEq I]

theorem Sampling.bind (run : Sampling x Z m M X d a c)
    {p : Test I G} {eval : Matching I G → Finset I → (A → ℝ) → ℝ}
    (h : ∀ N Y, Held x Z m N Y → Y.card = X.card+d → Moment valid (p N Y) (eval N Y)) :
    Moment valid (a p) (fun u => a (fun N Y => eval N Y u)) := by
  induction run with
  | done b => exact h _ _ b rfl
  | @next M X j f i P d child c a b pos step ih =>
    apply Moment.div _ (Nat.cast_nonneg _)
    apply Moment.sum (choices x Z M j f) (p:=fun t => child t p)
      (eval:=fun t u => child t (fun N Y => eval N Y u))
    intro t ht
    apply ih t ht
    intro N Y next card
    have := (b.child a ht).2
    exact h N Y next (by omega)

end ModularGame.Support
