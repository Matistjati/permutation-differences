import ModularGame.Long.ListTrial
import ModularGame.AppendBound
import ModularGame.SampleSupport

/-!
# Appending labels after an arbitrary continuation

The bound on the collision probability uses only the quadratic
energy before appending. The overlap score is for an arbitrary
loopless conflict relation fixed before drawing the labels.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {J α G : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {u : J → G} {Z H : Finset G} {X : Finset (J × J)} {B K d : ℕ}

omit [DecidableEq J] [Fintype G] [AddCommGroup G] in
theorem hit_count (u : J → G) (v : G) : (∑ i, hit (u i) v) = (Append.load u v:ℝ) := by
  simp [Append.load,hit]

omit [DecidableEq J] in
theorem appended_mean (u : J → G) (z : α → G) :
    quad (meanCounts (fun i a => u i + z a)) ≤ quad (fun w => (Append.load u w:ℝ)) := by
  have eq : meanCounts (fun i a => u i + z a) =
      fun w => avg (fun a => (Append.load u (w-z a):ℝ)) := by
    funext w
    simp only [← hit_count,meanCounts,law,Samples.total,hit,eq_sub_iff_add_eq]
  rw [eq]
  refine convex (fun a w => (Append.load u (w-z a):ℝ)) ?_
  intro a
  rw [quad_sum,quad_sum]
  exact (Equiv.sum_comp (Equiv.subRight (z a)) (fun w => (Append.load u w:ℝ)^2)).le

theorem appended_energy (u : J → G) (z : α → G) :
    avg (fun f => quad (counts (fun i a => u i + z a) f)) ≤
      quad (fun w => (Append.load u w:ℝ)) + Fintype.card J :=
  (collisions _).trans (add_le_add_left (appended_mean u z) _)

omit [Fintype G] in
theorem pair_risk [Nonempty ↥Z] (u : J → G) (test : Append.limit H Z K)
    (ne : ∀ p ∈ X, p.1 ≠ p.2) :
    avg (fun z : Append.Draw J Z =>
      flag (¬ Z.card * Append.score H u X z ≤ 4*(X.card*K))) ≤ 1/4 := by
  have le := Append.markov univ (fun z : Append.Draw J Z => Z.card * Append.score H u X z)
    (b:=X.card*K) (by rw [card_univ,← mul_sum]; exact Append.score_sum test ne u)
  rw [card_univ] at le
  simp only [avg,flag,not_le,sum_boole]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4),one_mul,mul_comm]
  exact_mod_cast le

omit [DecidableEq J] [Fintype α] [Nonempty α] in
theorem support_if {z : α → G} {u : J → G} (pos : 0 < Fintype.card J)
    (f : J → α)
    (low : quad (counts (fun i a => u i + z a) f) ≤
      4*((B:ℝ)+1)*Fintype.card J) :
    Fintype.card J ≤ 4*(B+1)*(Append.support (fun i => u i + z (f i))).card := by
  have le := (supported (fun i a => u i + z a) f univ).trans
    (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _))
  rw [card_univ,sq] at le
  have result : (Fintype.card J:ℝ) ≤
      4*((B:ℝ)+1)*((Append.support (fun i => u i + z (f i))).card:ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr pos)
    unfold Append.support
    linarith only [le]
  exact_mod_cast result

theorem support_risk [Nonempty ↥Z] (pos : 0 < Fintype.card J)
    (low : quad (fun w => (Append.load u w:ℝ)) ≤ (B:ℝ)*Fintype.card J) :
    avg (fun z : Append.Draw J Z =>
      flag (¬ Fintype.card J ≤ 4*(B+1)*(Append.support (Append.endpoint u z)).card)) ≤ 1/4 := by
  let f := fun z : Append.Draw J Z => quad (counts (fun i a => u i + a.val) z)
  have size : 0 < 4*((B:ℝ)+1)*Fintype.card J := by positivity
  have mean : avg f ≤ (B:ℝ)*Fintype.card J + Fintype.card J :=
    (appended_energy u (fun a : ↥Z => a.val)).trans (by gcongr)
  have risk := markov f (fun _ => quad_nn _) size
  have bound : avg f / (4*((B:ℝ)+1)*Fintype.card J) ≤ 1/4 := by
    rw [div_le_iff₀ size]
    linarith only [mean]
  apply le_trans _ (risk.trans bound)
  apply mono
  intro z
  by_cases good : f z ≤ 4*((B:ℝ)+1)*Fintype.card J
  · unfold Append.endpoint
    rw [flag_not (not_not.mpr (support_if (u:=u) (z:=fun a : ↥Z => a.val) pos z good))]
    exact flag_nn _
  rw [flag_of (lt_of_not_ge good)]
  unfold flag
  split <;> norm_num

omit [Nonempty α] in
theorem and_risk {P Q : α → Prop} {a b : ℝ}
    (p : avg (fun z => flag (¬ P z)) ≤ a)
    (q : avg (fun z => flag (¬ Q z)) ≤ b) :
    avg (fun z => flag (¬ (P z ∧ Q z))) ≤ a+b := by
  have line := mono (fun z => ListWalk.and_fail (P z) (Q z))
  rw [Samples.add] at line
  exact line.trans (add_le_add p q)

def Appended (H Z : Finset G) (u : J → G) (X : Finset (J × J)) (B K d : ℕ)
    (z : Append.Draw J Z) :=
  Fintype.card J ≤ 4*(B+1)*(Append.support (Append.endpoint u z)).card ∧
  Z.card * Append.score H u X z ≤ 4*(X.card*K) ∧
  Low (selected J ↥Z) d z

theorem independent [Nonempty ↥Z] (pos : 0 < Fintype.card J)
    (pre : quad (fun w => (Append.load u w:ℝ)) ≤ (B:ℝ)*Fintype.card J)
    (test : Append.limit H Z K) (ne : ∀ p ∈ X, p.1 ≠ p.2)
    (tail : (Z.card:ℝ)*Real.exp (2*(Fintype.card J/(Z.card:ℝ))-d) ≤ 1/8) :
    avg (fun z : Append.Draw J Z => flag (¬ Appended H Z u X B K d z)) ≤ 5/8 := by
  rw [show (5:ℝ)/8 = 1/4+(1/4+1/8) by norm_num]
  unfold Appended
  refine and_risk (support_risk pos pre) (and_risk (pair_risk u test ne) ?_)
  apply (identity_load _ _ _).trans
  simpa only [Fintype.card_coe] using tail

end ModularGame.Long
