import ModularGame.Retry

/-!
# Finite decision trees for one block of correction rounds

A draw is uniform on a displayed finite set. Every choice in a later
draw may depend on all previous outcomes. Charges are nonnegative.
A local repeat-until-accepted sampler can be represented by its
uniform terminal draw and its mean fee, justified by Retry.limit.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Template
universe u

inductive Law (α : Type u) : Type (u+1)
  | atom (a : α)
  | spend (fee : ℝ) (nonneg : 0 ≤ fee) (child : Law α)
  | draw (ι : Type u) (Ω : Finset ι) (positive : 0 < Ω.card) (act : ι → Law α)

namespace Law
variable {α β : Type u}

instance [Inhabited α] : Inhabited (Law α) := ⟨atom default⟩

def reaches : Law α → α → Prop
  | atom a, z => z = a
  | spend _ _ l, z => reaches l z
  | draw _ Ω _ a, z => ∃ i ∈ Ω, reaches (a i) z

def mean (l : Law α) (f : α → ℝ) : ℝ :=
  match l with
  | atom a => f a
  | spend _ _ c => c.mean f
  | draw _ Ω _ a => (∑ i ∈ Ω, (a i).mean f) / Ω.card

def cost : Law α → ℝ
  | atom _ => 0
  | spend c _ l => c + l.cost
  | draw _ Ω _ a => (∑ i ∈ Ω, (a i).cost) / Ω.card

def bind (l : Law α) (f : α → Law β) : Law β :=
  match l with
  | atom a => f a
  | spend c p r => spend c p (r.bind f)
  | draw ι Ω p a => draw ι Ω p (fun i => (a i).bind f)

theorem nonneg (l : Law α) : 0 ≤ l.cost := by
  induction l with
  | atom => exact le_rfl
  | spend c nn _ ih => exact add_nonneg nn ih
  | draw _ _ _ _ ih => exact div_nonneg (sum_nonneg fun i _ => ih i) (by positivity)

@[simp] theorem reaches_bind (l : Law α) (f : α → Law β) (z : β) :
    (l.bind f).reaches z ↔ ∃ a, l.reaches a ∧ (f a).reaches z := by
  induction l with
  | atom a => simp [bind,reaches]
  | spend => simpa [bind,reaches] using ‹_ ↔ _›
  | draw ι S p a ih =>
    simp only [bind,reaches,ih]
    constructor
    · rintro ⟨i,hi,x,hx,h⟩
      exact ⟨x,⟨i,hi,hx⟩,h⟩
    rintro ⟨x,⟨i,hi,hx⟩,h⟩
    exact ⟨i,hi,x,hx,h⟩

@[simp] theorem mean_bind (l : Law α) (f : α → Law β) (g : β → ℝ) :
    (l.bind f).mean g = l.mean fun a => (f a).mean g := by
  induction l <;> simp_all only [bind,mean]

@[simp] theorem cost_bind (l : Law α) (f : α → Law β) :
    (l.bind f).cost = l.cost + l.mean fun a => (f a).cost := by
  induction l <;> simp_all only [bind,cost,mean,zero_add,add_assoc,sum_add_distrib,add_div]

@[simp] theorem mean_const (l : Law α) (v : ℝ) : l.mean (fun _ => v) = v := by
  induction l with
  | atom => rfl
  | spend => assumption
  | draw ι S p a ih =>
    simp only [mean,ih,sum_const,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)

theorem mono (l : Law α) {f g : α → ℝ}
    (cmp : ∀ a, l.reaches a → f a ≤ g a) : l.mean f ≤ l.mean g := by
  induction l with
  | atom a => exact cmp a rfl
  | spend _ _ _ ih => exact ih cmp
  | draw ι S p a ih =>
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum fun i hi => ih i fun z hz => cmp z ⟨i,hi,hz⟩

theorem upper (l : Law α) {f : α → ℝ} {a : ℝ}
    (cmp : ∀ x, l.reaches x → f x ≤ a) : l.mean f ≤ a :=
  (l.mono (g:=fun _ => a) cmp).trans (l.mean_const a).le

theorem lower (l : Law α) {f : α → ℝ} {a : ℝ}
    (cmp : ∀ x, l.reaches x → a ≤ f x) : a ≤ l.mean f :=
  (l.mean_const a).symm.le.trans (l.mono (f:=fun _ => a) cmp)

theorem add (l : Law α) (f g : α → ℝ) :
    l.mean (fun a => f a+g a) = l.mean f + l.mean g := by
  induction l <;> simp_all only [mean,sum_add_distrib,add_div]

theorem sub (l : Law α) (f g : α → ℝ) :
    l.mean (fun a => f a-g a) = l.mean f - l.mean g := by
  induction l <;> simp_all only [mean,sum_sub_distrib,sub_div]

theorem scale (l : Law α) (v : ℝ) (f : α → ℝ) :
    l.mean (fun a => v*f a) = v*l.mean f := by
  induction l <;> simp_all only [mean,← mul_sum,mul_div_assoc]

open scoped Classical in
def prob (l : Law α) (p : α → Prop) := l.mean fun a => if p a then 1 else 0

theorem prob_nonneg (l : Law α) (p : α → Prop) : 0 ≤ l.prob p := by
  unfold prob
  apply l.lower
  intro a _
  split <;> norm_num

theorem prob_le (l : Law α) (p : α → Prop) : l.prob p ≤ 1 := by
  unfold prob
  apply l.upper
  intro a _
  split <;> norm_num

theorem hits {l : Law α} {p : α → Prop} (pos : 0 < l.prob p) :
    ∃ a, l.reaches a ∧ p a := by
  by_contra! h
  apply not_le.mpr pos
  unfold prob
  exact l.upper fun a ha => (ite_eq_right (h a ha)).le

/-- Truncating a restart after t independent blocks. -/
def restart (l : Law α) (p : α → Prop) (fee : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => fee + (1-l.prob p)*restart l p fee t

theorem restart_limit (l : Law α) (p : α → Prop) (pos : 0 < l.prob p) (fee : ℝ) :
    Tendsto (l.restart p fee) atTop (nhds (fee/l.prob p)) := by
  have formula (t : ℕ) :
      l.restart p fee t = (1-(1-l.prob p)^t)*(fee/l.prob p) := by
    induction t with
    | zero => simp [restart]
    | succ t ih =>
      rw [restart,ih,pow_succ]
      field_simp
      ring
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (l.prob_le p)) (by linarith : 1-l.prob p < 1)
  simpa only [funext formula,sub_zero,one_mul] using
    ((tendsto_const_nhds (x:=(1:ℝ))).sub tend).mul (tendsto_const_nhds (x:=fee/l.prob p))

theorem succeeds (l : Law α) (p : α → Prop) (pos : 0 < l.prob p) :
    Tendsto (l.restart p (l.prob p)) atTop (nhds 1) := by
  simpa [pos.ne'] using l.restart_limit p pos (l.prob p)

end Law
end ModularGame.Template
