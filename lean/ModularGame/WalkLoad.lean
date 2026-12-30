import ModularGame.SampleTail
import ModularGame.WalkLoss

/-!
# Resource intensity for sampled walks

For a fixed label sequence every source position varies bijectively
with the start. In particular at most Q occurrences of a given vertex
are seen across the starts. Averaging this bound suffices for a
concentration estimate without conditioning on any discards.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Samples

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {R : Finset G} {Q j : ℕ}

def position (σ : Equiv.Perm G) (x : α → G) (u : G) (e : Packet α j)
    (t : Fin (j+1)) : G :=
  Fin.cases u (fun i => σ.symm (endpoint σ x u i.val (initial e i))) t

omit [Fintype α] [Nonempty α] [Fintype G] [DecidableEq G] in
theorem position_injective (σ : Equiv.Perm G) (x : α → G) (e : Packet α j)
    (t : Fin (j+1)) : Function.Injective (fun u => position σ x u e t) := by
  cases t using Fin.cases with
  | zero =>
    intro u v eq
    simpa [position] using eq
  | succ i =>
    intro u v eq
    exact (bijective σ x i.val (initial e i)).injective (by simpa [position] using eq)

def uses (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G) (x : α → G)
    (h : G) : α ⊕ G → Index R Q → Packet α j → Prop
  | .inl a, _,e => ∃ t, e t = a
  | .inr v, i,e => ∃ t, position σ x (h-i.1.val) e t = v

omit [Fintype G] [DecidableEq G] [Fintype α] [Nonempty α] in
theorem fixed_vertex (R : Finset G) (Q : ℕ) (σ : Equiv.Perm G) (x : α → G)
    (h v : G) (e : Packet α j) (t : Fin (j+1)) :
    ∑ i : Index R Q, flag (position σ x (h-i.1.val) e t = v) ≤ (Q:ℝ) := by
  let p := fun i : Index R Q => position σ x (h-i.1.val) e t = v
  let S := univ.filter p
  have cap : S.card ≤ Q := by
    apply le_trans _ (Fintype.card_fin Q).le
    rw [← card_univ]
    apply card_le_card_of_injOn (fun i : Index R Q => i.2)
    · exact fun _ _ => mem_univ _
    intro a ha b hb eq
    have same := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact Prod.ext (Subtype.ext (sub_right_inj.mp (position_injective σ x e t same))) eq
  have num : ∑ i, flag (p i) = (S.card:ℝ) := by
    rw [← show (∑ _i ∈ S, (1:ℝ)) = (S.card:ℝ) by simp]
    unfold S
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by
      unfold p
      by_cases hi : position σ x (h-i.1.val) e t = v <;> simp [flag,hi]
  exact num.le.trans (Nat.cast_le.mpr cap)

omit [Fintype G] [DecidableEq G] in
theorem vertex_bound (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G) (x : α → G)
    (h v : G) :
    ∑ i, avg (fun e => flag (uses R Q j σ x h (.inr v) i e)) ≤
      ((j:ℝ)+1)*Q := by
  let f (i : Index R Q) (e : Packet α j) (t : Fin (j+1)) : Prop :=
    position σ x (h-i.1.val) e t = v
  simp only [uses]
  apply (sum_le_sum (s:=univ) (fun i _ => mono (fun e => union (f i e)))).trans
  simp only [total]
  rw [sum_comm]
  have line (t : Fin (j+1)) :
      ∑ i, avg (fun e => flag (f i e t)) ≤ (Q:ℝ) := by
    rw [← total (fun e i => flag (f i e t))]
    exact (mono (fun e => fixed_vertex R Q σ x h v e t)).trans_eq (constant _)
  simpa using sum_le_sum (s:=univ) (fun t _ => line t)

omit [Fintype G] [DecidableEq G] in
theorem label_bound (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G) (x : α → G)
    (h : G) (a : α) :
    ∑ i, avg (fun e => flag (uses R Q j σ x h (.inl a) i e)) ≤
      ((j:ℝ)+1)*(R.card*Q/Fintype.card α) := by
  have line (t : Fin (j+1)) : avg (fun e : Packet α j => flag (e t = a)) =
      1/(Fintype.card α:ℝ) := (single t (fun z => flag (z = a))).trans (one a)
  have bound := mono (fun e : Packet α j => union (fun t => e t = a))
  simp only [total,line,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  simp only [uses]
  apply (sum_le_sum (s:=univ) (fun _i : Index R Q => fun _ => bound)).trans_eq
  simp only [sum_const,card_univ,Index,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

def intensity (m a Q j : ℕ) : ℝ := ((j:ℝ)+1) * max (Q:ℝ) (m*Q/(a:ℝ))

omit [Fintype G] [DecidableEq G] in
theorem load_bound (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G) (x : α → G)
    (h : G) (u : α ⊕ G) :
    ∑ i, avg (fun e => flag (uses R Q j σ x h u i e)) ≤
      intensity R.card (Fintype.card α) Q j := by
  cases u with
  | inl a =>
    exact (label_bound R Q j σ x h a).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  | inr v =>
    exact (vertex_bound R Q j σ x h v).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

theorem simultaneous (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G) (x : α → G)
    (d : ℝ) :
    avg (fun h => avg (fun z => flag (¬ Low (uses R Q j σ x h) d z))) ≤
      (Fintype.card α + (Fintype.card G:ℝ)) *
        Real.exp (2*intensity R.card (Fintype.card α) Q j-d) := by
  have bound := mono (fun h => load_tail (load_bound R Q j σ x h) d)
  rw [constant,Fintype.card_sum,Nat.cast_add] at bound
  exact bound

end ModularGame.Samples
