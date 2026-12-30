import ModularGame.SampleCollision
import ModularGame.WalkEnergy

/-!
# Exact distribution of the endpoint

After the first step, each additional draw uses the same fixed
permutation to recover the next source. A draw samples an occurrence.
The corresponding values in the group need not be distinct.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Samples
open Smooth

variable {α β G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G]

theorem law_kernel (f : α → G) : Flow.Kernel 1 (law f) := by
  refine ⟨by decide,law_nn f,law_mass f,?_⟩
  intro i
  rw [Nat.cast_one,one_mul]
  exact (single_le_sum (f:=law f) (fun v _ => law_nn f v) (mem_univ i)).trans_eq (law_mass f)

omit [Nonempty α] in
theorem map_average (f : α → G) (g : G → ℝ) :
    avg (fun z => g (f z)) = ∑ i, law f i * g i := by
  simp only [law,← right]
  rw [← total (fun z w => hit (f z) w * g w)]
  simp [hit]

variable [AddCommGroup G]

omit [Fintype G] [Nonempty α] in
theorem translated (x : α → G) (v w : G) :
    law (fun a => v + x a) w = law x (w-v) := by
  have eq (a : α) : v + x a = w ↔ x a = w-v := by
    rw [add_comm,eq_sub_iff_add_eq]
  simp only [law,hit,eq]

def endpoint (σ : Equiv.Perm G) (x : α → G) (u : G) : (j : ℕ) → (Fin (j+1) → α) → G
  | 0,e => u + x (e 0)
  | j+1,e => σ.symm (endpoint σ x u j (Fin.init e)) + x (e (Fin.last (j+1)))

omit [Fintype α] [Nonempty α] [Fintype G] [DecidableEq G] in
theorem bijective (σ : Equiv.Perm G) (x : α → G) (j : ℕ) (e : Fin (j+1) → α) :
    Function.Bijective (fun u => endpoint σ x u j e) := by
  induction j with
  | zero => exact (Equiv.addRight (x (e 0))).bijective
  | succ j ih =>
    exact (Equiv.addRight (x (e (Fin.last (j+1))))).bijective.comp
      (σ.symm.bijective.comp (ih (Fin.init e)))

omit [Nonempty α] in
theorem law_step (σ : Equiv.Perm G) (x : α → G) (u w : G) (j : ℕ) :
    law (endpoint σ x u (j+1)) w =
      ∑ v, law (endpoint σ x u j) v * step (law x) σ v w := by
  let e := Fin.snocEquiv (n:=j+1) (fun _ => α)
  let f (z : Fin (j+2) → α) := hit (endpoint σ x u (j+1) z) w
  have eq (a : α) (z : Fin (j+1) → α) :
      f (e (a,z)) = hit (σ.symm (endpoint σ x u j z) + x a) w := by
    simp [f,e,Fin.snocEquiv,endpoint]
  change avg f = _
  rw [← move e f,product,commute]
  simp only [eq]
  rw [← map_average (endpoint σ x u j) (fun v => step (law x) σ v w)]
  exact congrArg avg (funext fun z => translated x (σ.symm (endpoint σ x u j z)) w)

theorem walk_law (σ : Equiv.Perm G) (x : α → G) (u w : G) (j : ℕ) :
    law (endpoint σ x u j) w = short (law x) σ j u w := by
  induction j generalizing w with
  | zero =>
    rw [short,pow_zero,mul_one]
    change avg (fun e : Fin 1 → α => hit (u+x (e 0)) w) = law x (w-u)
    rw [single 0 (fun a => hit (u+x a) w)]
    exact translated x u w
  | succ j ih =>
    rw [law_step,short,pow_succ,← Matrix.mul_assoc,Matrix.mul_apply]
    exact sum_congr rfl fun v _ => congrArg (· * _) (ih v)

end ModularGame.Samples
