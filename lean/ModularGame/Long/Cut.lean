import ModularGame.Long.Network

/-!
# Lifting the quadratic cut estimate to integral circulation
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Flow Flow.Split

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {D : Finset G} {s : G → ℕ} {F B C j : ℕ} {H N P : ℝ} {g : G → ℝ}

theorem cut (A U : Finset G) (σ : Equiv.Perm G) (bc : B ≤ C)
    (bound : (F:ℝ) + (∑ q ∈ A, (s q:ℝ)) ≤
      (∑ q, (s q:ℝ)) + B * A.card + ((C:ℝ)-B)*(boundary A D σ).card) :
    F ≤ crossing s D F B C A U σ := by
  let jump (q a : G) := if σ.symm q+a ∈ A then 0 else F
  by_cases high : ∃ q ∈ U, ∃ a ∈ D, σ.symm q + a ∉ A
  · obtain ⟨q,hq,a,ha,exit⟩ := high
    have eq : F = jump q a := by simp [jump,exit]
    apply Nat.le_add_left_of_le
    exact (le_of_eq eq).trans ((single_le_sum (f:=jump q) (fun _ _ => Nat.zero_le _) ha).trans
      (single_le_sum (f:=fun i => ∑ b ∈ D, jump i b) (fun _ _ => Nat.zero_le _) hq))
  have sub : boundary A D σ ⊆ A \ U := by
    intro q hq
    obtain ⟨ha,h⟩ := mem_filter.mp hq
    exact mem_sdiff.mpr ⟨ha,fun hu => high ⟨q,hu,h⟩⟩
  have x : ((boundary A D σ).card : ℝ) ≤ (A \ U).card := by exact_mod_cast card_le_card sub
  have y : (A.card : ℝ) ≤ (A \ U).card + (U.card : ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s:=A) (t:=U)
  have nn : 0 ≤ (C:ℝ)-B := sub_nonneg.mpr (Nat.cast_le.mpr bc)
  have all := sum_sdiff (f:=fun q => (s q:ℝ)) (subset_univ A)
  apply Nat.le_add_right_of_le
  have e : (F:ℝ) ≤ (∑ q ∈ univ \ A, (s q:ℝ)) + C*(A \ U).card + B*U.card := by
    linarith only [all,bound,mul_le_mul_of_nonneg_left x nn,
      mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) B)]
  exact_mod_cast e

theorem Chain.integral (run : Chain D N H (fun q => s q) g j)
    (np : 0 < N) (hp : 0 ≤ H) (last : energy g ≤ N*P)
    (room : (F:ℝ)+N/8 ≤ ∑ q, (s q:ℝ)) (sink : 2*(j+1:ℝ)*P ≤ B)
    (gate : (B:ℝ)+2*j*(j+1:ℝ)*H ≤ C) (σ : Equiv.Perm G) :
    ∃ f, (graph s D F B C σ).Circulation f := by
  refine Long.integral (fun A U => Long.cut A U σ ?_ ?_)
  · exact Nat.cast_le.mp ((le_add_of_nonneg_right (by positivity)).trans gate)
  have price : 2*j*(j+1:ℝ)*H ≤ (C:ℝ)-B := le_sub_iff_add_le'.mpr gate
  linarith only [run.cut np last A σ,room,
    mul_le_mul_of_nonneg_right sink (Nat.cast_nonneg (α:=ℝ) A.card),
    mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α:=ℝ) (boundary A D σ).card)]

end ModularGame.Long
