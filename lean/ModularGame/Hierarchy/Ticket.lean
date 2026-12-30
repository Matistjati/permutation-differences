import ModularGame.Hierarchy.Heavy

/-!
# Exact inspection tickets and their work

A ticket is uniform in [0,e·2^(k+1)). The work includes an L-term
scan and a charge of (k+2)·2^i for each inspected level. The
inequalities use the unnormalized finite counting measure.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

def tickets (e k : ℕ) := e*2^(k+1)

def quota (n L e k i : ℕ) := min (tickets e k) (n*L*2^(k+1-i))

def charge (n L e k t : ℕ) :=
  L + (k+2)*∑ i ∈ range (k+2), if t < quota n L e k i then 2^i else 0

variable {n L e k i j q u : ℕ}

theorem tickets_at (level : i < k+2) (e : ℕ) :
    tickets e k = e*2^i*2^(k+1-i) := by
  unfold tickets
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i ≤ k+1)]

theorem quota_le (n L e k i : ℕ) : quota n L e k i ≤ tickets e k := min_le_left _ _

theorem quota_mono (n L e k : ℕ) (level : i ≤ j) :
    quota n L e k j ≤ quota n L e k i :=
  min_le_min le_rfl (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left level _)))

theorem first_level (small : e ≤ n) (lp : 0 < L) (k : ℕ) :
    quota n L e k 0 = tickets e k := by
  rw [quota,Nat.sub_zero]
  exact min_eq_left (Nat.mul_le_mul_right _ (small.trans (Nat.le_mul_of_pos_right _ lp)))

theorem quota_cost (level : i < k+2) (n L e : ℕ) :
    quota n L e k i * 2^i * e ≤ n*L*tickets e k := by
  calc
    _ ≤ n*L*2^(k+1-i)*2^i*e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_right _ _))
    _ = _ := by rw [tickets_at level]; ring

theorem below (limit : q ≤ u) (w : ℕ) :
    (∑ t ∈ range u, if t < q then w else 0) = q*w := by
  rw [← sum_filter,show (range u).filter (· < q) = range q by
    ext t; simp; omega,sum_const,card_range,smul_eq_mul]

theorem charge_bound (small : e ≤ n) (k L : ℕ) :
    (∑ t ∈ range (tickets e k), charge n L e k t) * e ≤
      2*(k+2)^2*n*L*tickets e k := by
  have line (i : ℕ) (hi : i ∈ range (k+2)) :
      (∑ t ∈ range (tickets e k), if t < quota n L e k i then 2^i else 0)*e ≤
      n*L*tickets e k := by
    rw [below (quota_le _ _ _ _ _)]
    exact quota_cost (mem_range.mp hi) n L e
  have bound := sum_le_sum line
  rw [← sum_mul,sum_comm,sum_const,card_range,smul_eq_mul] at bound
  unfold charge
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum,add_mul,mul_assoc (k+2)]
  have scan : tickets e k * L * e ≤ (k+2)^2*n*L*tickets e k := by
    have le : e ≤ (k+2)^2*n := small.trans (Nat.le_mul_of_pos_left _ (by positivity))
    apply (Nat.mul_le_mul_left (tickets e k * L) le).trans
    exact le_of_eq (by ring)
  linarith [Nat.mul_le_mul_left (k+2) bound]

theorem Forest.gain {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {D r : ℕ} {σ : Equiv.Perm G} {x : ℕ → G} {trees : G → Tree} {A : Finset G}
    (f : Forest σ x D k trees) (size : D ≤ 2^k) (scale : 2^k ≤ 2*D)
    (small : D ≤ Fintype.card G) (lp : 0 < L) (rp : 0 < r) (cap : e ≤ 3*L*r)
    (abundant : 2*Fintype.card G*e ≤ 3*(D*A.card)*L)
    (plenty : 2*Fintype.card G*(r-1) < D*A.card) :
    let n := Fintype.card G
    let W := weights σ x D A
    ∃ i < k+2,
      let row := rows trees W k r i
      let w (j : Node G) := weight (W j.1) (block row j)
      D*A.card*tickets e k ≤
        192*(k+2)^2*quota n L e k i*∑ j ∈ nodes row,w j * min (w j) r := by
  intro n W
  obtain ⟨i,hi,many⟩ := f.common size plenty
  let row := rows trees W k r i
  let w (j : Node G) := weight (W j.1) (block row j)
  have short : 2^i ≤ 4*n := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ k+1)).trans
    rw [pow_succ]
    unfold n
    omega
  have few : (nodes row).card * 2^i ≤ 4*n*n :=
    (f.count scale hi W r).trans (Nat.mul_le_mul_left _ small)
  refine ⟨i,hi,?_⟩
  have h := weighted_gain (nodes row) w Fintype.card_pos lp
    (by omega : 0 < k+2) rp cap short abundant few many (2^(k+1-i))
  rw [← tickets_at hi] at h
  exact h

end ModularGame.Hierarchy
