import ModularGame.Long.Tests
import ModularGame.Frequency

/-!
# Integral continuations for the actual surviving packets

A path meeting any unused destination will be discarded, including
a final unused destination of an initial packet. We may therefore
count the latter as supply when applying the cut estimate.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {D U : Finset G} {μ : G → ℝ} {k j d r Q R B C : ℕ} {η K A : ℝ}
  {tests : List (Flow.Stage G)} {σ : Equiv.Perm G} {x : α → G}

def available (σ : Equiv.Perm G) (x : α → G) (h : G) (z : Draws α U Q j) :=
  freq (survivors σ x h z) (fun i => walks U Q j σ x h i (z i))

omit [Fintype α] [Nonempty α] [Fintype G] in
theorem available_le (h w : G) (z : Draws α U Q j) :
    (available σ x h z w:ℝ) ≤ counts (walks U Q j σ x h) z w := by
  let f := fun i => walks U Q j σ x h i (z i)
  apply (Nat.cast_le.mpr (freq_mono (subset_univ (survivors σ x h z)) f w)).trans
  unfold freq
  rw [← sum_boole]
  unfold counts
  exact le_of_eq (sum_congr rfl fun i _ => by simp [hit,f])

omit [Fintype α] [Nonempty α] in
theorem available_mass (h : G) (z : Draws α U Q j)
    (many : 2 ≤ U.card*Q) (kept : loss σ x h z ≤ U.card*(Q:ℝ)/8) :
    (↑((U.card*Q+1)/2:ℕ):ℝ) + (U.card*(Q:ℝ))/8 ≤ ∑ q, (available σ x h z q:ℝ) := by
  rw [← Nat.cast_sum,available,freq_sum]
  have low : 4*((U.card*Q+1)/2) ≤ 3*(U.card*Q) := by omega
  have high : (4:ℝ)*(↑((U.card*Q+1)/2:ℕ):ℝ) ≤ 3*(U.card*(Q:ℝ)) := by exact_mod_cast low
  linarith only [loss_eq σ x h z,kept,high]

omit [Fintype α] [Nonempty α] in
theorem Scheme.extend (a : Scheme D d k r Q μ tests)
    (h : G) (z : Draws α U Q j) (many : 2 ≤ U.card*Q) (pp : 0 ≤ limit r K η) (cap : Q ≤ R*d)
    (b : Bounded (counts (walks U Q j σ x h) z) (U.card*(Q:ℝ)) (limit r K η) Q tests)
    (kept : loss σ x h z ≤ U.card*(Q:ℝ)/8)
    (sink : 2*(r+1:ℝ)*limit r K η ≤ B)
    (gate : (B:ℝ)+2*r*(r+1:ℝ)*(4*k*limit r K η*R) ≤ C)
    (bp : 0 < B) (cp : 0 < C) (room : 8*U.card*C ≤ U.card*Q) :
    ∃ V, Paths (available σ x h z) D U ((U.card*Q+1)/2) B C σ V ∧ U.card*Q ≤ 4*V.card := by
  have np : 0 < U.card*(Q:ℝ) := by exact_mod_cast (show 0 < U.card*Q by omega)
  have cut := a.bounded b (fun w => Nat.cast_nonneg (available σ x h z w))
    (fun w => available_le h w z)
  obtain ⟨V,ok⟩ := a.paths np pp cap cut (available_mass h z many kept) sink gate bp cp σ U
  have size := ok.many
  rw [mul_assoc] at room
  exact ⟨V,ok,by omega⟩

end ModularGame.Long
