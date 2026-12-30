import ModularGame.Cutoff.Main

/-!
# Positive mass survives larger cutoffs

A restart can replace a result with an earlier one, so probabilities
need not increase with the cutoff. For a fixed finite cutoff we can
nevertheless bound the possible loss by a finite factor. This is
enough to recover the full support at the limit.
-/
open Finset Filter
open scoped Classical
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

variable {A B : Type*} {P : A → Prop} {Q : B → Prop} {a : Run A}
  {f : A → Run B} {b : ℝ}

structure Persists (P : A → Prop) (a : Run A) : Prop where
  law : Outputs.Law P a.done a.out
  later : ∀ t, ∃ d : ℝ, 0 < d ∧ ∀ s ≥ t,
    ∀ u : A → ℝ, (∀ i, 0 ≤ u i) → a.out t u ≤ d * a.out s u

theorem persists (run : Outputs.Law P a.done a.out ∧ Grows a.out) : Persists P a :=
  ⟨run.1,fun _ => ⟨1,one_pos,fun _ le u nn => (run.2 u nn le).trans_eq (one_mul _).symm⟩⟩

theorem Persists.add (run : Persists P a) (c : ℝ) : Persists P (a.add c) :=
  ⟨run.law,run.later⟩

theorem restart_le_mul {p : ℝ} (low : 0 ≤ p) (hi : p ≤ 1) (nn : 0 ≤ b) (t : ℕ) :
    Samples.restart p b t ≤ t*b := by
  induction t with
  | zero => simp [Samples.restart]
  | succ t ih =>
    rw [Samples.restart,Nat.cast_succ,add_mul,one_mul,add_comm ((t:ℝ)*b)]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (Samples.restart_nonneg hi nn _)
      (sub_le_self 1 low)).trans ih)

theorem retry_persists (run : Outputs.Law P a.done a.out ∧ Grows a.out) :
    Persists P a.retry := by
  refine ⟨run.1.retry,fun t => ⟨t+1,by positivity,?_⟩⟩
  intro s le u nn
  have pos (j : ℕ) : 0 ≤ a.out j u :=
    cut_nonnegative (run.1 j).1 (fun i _ => nn i)
  change Samples.restart (a.done t) (a.out t u) t ≤
    ((t:ℝ)+1) * Samples.restart (a.done s) (a.out s u) s
  cases s with
  | zero =>
    have : t = 0 := by omega
    subst t
    simp [Samples.restart]
  | succ k =>
    have extra : a.out (k+1) u ≤ Samples.restart (a.done (k+1)) (a.out (k+1) u) (k+1) := by
      rw [Samples.restart]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (run.1 _).2)
        (Samples.restart_nonneg (run.1 _).2 (pos _) _))
    exact (restart_le_mul (weight_nonneg (run.1 _).1) (run.1 _).2 (pos t) t).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) ((run.2 u nn le).trans extra)
        (pos t) (by positivity))

theorem Persists.bind (run : Persists P a)
    (next : ∀ i, P i → Outputs.Law Q (f i).done (f i).out ∧ Grows (f i).out) :
    Persists Q (a.bind f) := by
  refine ⟨run.law.bind (r:=fun i => (f i).done) (F:=fun i => (f i).out)
    (fun i hi => (next i hi).1),?_⟩
  intro t
  obtain ⟨d,pos,later⟩ := run.later t
  refine ⟨d,pos,?_⟩
  intro s le u nn
  let v (i : A) := (f i).out t u
  let y (i : A) := max (v i) 0
  have eq (i : A) (hi : P i) : y i = v i :=
    max_eq_left (cut_nonnegative ((next i hi).1 t).1 (fun j _ => nn j))
  change a.out t v ≤ d * a.out s (fun i => (f i).out s u)
  rw [← equal_on (run.law t).1 eq]
  exact (later s le y (fun _ => le_max_right _ _)).trans (mul_le_mul_of_nonneg_left
    ((run.law s).1.mono fun i hi => (eq i hi).trans_le ((next i hi).2 u nn le)) pos.le)

theorem persists_parallel {J : Type*} [Fintype J] [Fintype A]
    {kids : J → Run A} {ok : J → A → Prop} (run : ∀ i, Persists (ok i) (kids i))
    (pack : (J → A) → B) : Persists (tuples ok pack) (parallel kids pack) := by
  refine ⟨parallel_law (fun i => (run i).law) pack,?_⟩
  intro t
  choose d pos later using fun i => (run i).later t
  refine ⟨∏ i, d i,prod_pos (fun i _ => pos i),?_⟩
  intro s le u nn
  unfold parallel together product
  dsimp only
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm (∏ i, d i),← prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => ((run j).law t).1.nonneg _)
    (fun j _ => later j s le (fun v => if v = z j then 1 else 0)
      (by intro i; split <;> norm_num))) (nn _)

/-- Support of the limiting distribution is the union of the finite supports. -/
theorem Persists.support (run : Persists P a) (u : A → ℝ) (nn : ∀ i, 0 ≤ u i)
    (lim : Tendsto (fun t => a.out t u) atTop (nhds b)) :
    0 < b ↔ ∃ t, 0 < a.out t u := by
  refine ⟨fun pos => (lim.eventually (lt_mem_nhds pos)).exists,?_⟩
  rintro ⟨t,positive⟩
  obtain ⟨d,pos,later⟩ := run.later t
  have cmp : a.out t u ≤ d*b :=
    ge_of_tendsto (lim.const_mul d) ((eventually_ge_atTop t).mono
      (fun s le => later s le u nn))
  exact pos_of_mul_pos_right (positive.trans_le cmp) pos.le

end ModularGame.Cutoff
