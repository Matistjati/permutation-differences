import ModularGame.Long.Lists
import ModularGame.Long.Convex

/-!
# The quadratic gain from uniform prefix lengths
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long.ListWalk
open Samples Smooth

variable {G H α β : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
  {σ : Equiv.Perm G} {x : α → G} {g : β → ℕ → G}
  {W : Finset G} {φ : G →+ H} {c : H} {t : G} {j r : ℕ}

abbrev Draw (α β : Type*) (j r : ℕ) := β × Fin (r+1) × Packet α j

def record (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (j r : ℕ)
    (t : G) (l : ℕ → G) (i : Fin (r+1)) (e : Packet α j) (w : G) :=
  flag (Live W σ x t e l r ∧ dest σ x t e l i.val = w)

def terminal (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G)
    (j r : ℕ) (t : G) (z : Draw α β j r) (w : G) :=
  record W σ x j r t (g z.1) z.2.1 z.2.2 w

def allVisits (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G)
    (j r : ℕ) (t : G) (z : Draw α β j r) (w : G) :=
  ∑ i, record W σ x j r t (g z.1) i z.2.2 w

omit [DecidableEq G] in
theorem Cosets.distinct (a : Cosets W σ x g r φ c)
    (u : G) (b : β) (w : G) {e f : Packet α j} {i k : Fin (r+1)}
    (hi : record W σ x j r u (g b) i e w ≠ 0)
    (hk : record W σ x j r u (g b) k f w ≠ 0) : i = k := by
  unfold record flag at hi hk
  split at hi
  next h =>
    split at hk
    next t => exact a.separate_times h.1 t.1 (h.2.trans t.2.symm)
    contradiction
  contradiction

variable [Fintype α] [Nonempty α] [Fintype G] {K : ℝ}

def slice (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (j r : ℕ)
    (u : G) (l : ℕ → G) (i : Fin (r+1)) (w : G) :=
  avg (fun e => record W σ x j r u l i e w)

theorem slice_quad (base : ∀ t, quad ((short (law x) σ j).row t) ≤ K)
    (W : Finset G) (t : G) (l : ℕ → G) (i : Fin (r+1)) :
    quad (slice W σ x j r t l i) ≤ K := by
  let p := path σ l i.val
  have line (w : G) : slice W σ x j r t l i w ≤ short (law x) σ j t (p.symm w) := by
    rw [← walk_law]
    apply mono
    intro e
    unfold record flag hit
    split
    next h =>
      have eq : endpoint σ x t j e = p.symm w := (Equiv.eq_symm_apply p).mpr h.2
      rw [ite_eq_left eq]
    split <;> norm_num
  have nn (w : G) : 0 ≤ slice W σ x j r t l i w :=
    div_nonneg (sum_nonneg (fun _ _ => flag_nn _)) (by positivity)
  rw [quad_sum]
  apply (sum_le_sum (s:=univ) (fun w _ => pow_le_pow_left₀ (nn w) (line w) 2)).trans
  rw [Equiv.sum_comp p.symm (fun w => (short (law x) σ j t w)^2)]
  simpa only [quad_sum,row_apply] using base t

omit [Fintype G] [Nonempty α] [DecidableEq G] in
theorem slice_nonzero {l : ℕ → G} {w : G} {i : Fin (r+1)}
    (ne : slice W σ x j r t l i w ≠ 0) : ∃ e, record W σ x j r t l i e w ≠ 0 := by
  by_contra! h
  apply ne
  simp [slice,avg,h]

variable [Fintype β] [Nonempty β]

theorem Cosets.terminal_row (a : Cosets W σ x g r φ c)
    (base : ∀ t, quad ((short (law x) σ j).row t) ≤ K) (t : G) :
    quad ((matrix (terminal W σ x g j r)).row t) ≤ K / ((r:ℝ)+1) := by
  let f (b : β) (w : G) := avg (fun i => slice W σ x j r t (g b) i w)
  have eq : (matrix (terminal W σ x g j r)).row t = fun w => avg (fun b => f b w) := by
    funext w
    change avg (fun z => terminal W σ x g j r t z w) = _
    rw [Samples.product]
    exact congrArg avg (funext fun b => Samples.product _)
  rw [eq]
  apply convex f
  intro b
  rw [← Nat.cast_one,← Nat.cast_add,← Fintype.card_fin (r+1)]
  apply disjoint_avg (slice W σ x j r t (g b)) _ (slice_quad base _ _ _)
  intro w i k hi hk
  obtain ⟨e,he⟩ := slice_nonzero hi
  obtain ⟨f,hf⟩ := slice_nonzero hk
  exact a.distinct _ _ _ he hf

omit [DecidableEq G] [Fintype G] [Nonempty α] [Nonempty β] in
theorem allVisits_matrix (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G)
    (j r : ℕ) (u w : G) :
    matrix (allVisits W σ x g j r) u w =
      ((r:ℝ)+1) * matrix (terminal W σ x g j r) u w := by
  change avg (fun z => allVisits W σ x g j r u z w) =
    ((r:ℝ)+1) * avg (fun z => terminal W σ x g j r u z w)
  rw [Samples.product,Samples.product,← Samples.scale]
  apply congrArg avg
  funext b
  rw [Samples.product,Samples.product]
  unfold allVisits terminal
  dsimp only
  rw [constant,Samples.total]
  simp only [avg,Fintype.card_fin,Nat.cast_succ]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem Cosets.visit_row (a : Cosets W σ x g r φ c)
    (base : ∀ t, quad ((short (law x) σ j).row t) ≤ K) (t : G) :
    quad ((matrix (allVisits W σ x g j r)).row t) ≤ ((r:ℝ)+1)*K := by
  have b := a.terminal_row base t
  rw [le_div_iff₀ (by positivity)] at b
  simp only [quad_sum,row_apply,allVisits_matrix,mul_pow,← mul_sum]
  simp only [quad_sum,row_apply] at b
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (r:ℝ)+1)]

end ModularGame.Long.ListWalk
