import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consecutive balanced digit blocks

Cut the d residue classes at ceilings of j d / q, for 0 ≤ j ≤ q.
The block containing i is ⌊iq/d⌋, with no search over the blocks.
-/
namespace ModularGame.Ranks
variable {d q r u : ℕ}

def start (d q j : ℕ) := j*d ⌈/⌉ q
def width (d q j : ℕ) := start d q (j+1) - start d q j

theorem start_le (qp : 0 < q) (i j : ℕ) :
    start d q j ≤ i ↔ j*d ≤ i*q := by
  rw [start,ceilDiv_le_iff_le_mul qp,Nat.mul_comm q i]

theorem start_bounds (qp : 0 < q) (j : ℕ) :
    j*d ≤ start d q j*q ∧ start d q j*q < j*d+q := by
  refine ⟨(start_le qp _ _).mp le_rfl,?_⟩
  rw [start,Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.div_mul_le_self _ _).trans_lt (by omega)

theorem start_end (qp : 0 < q) (j : Fin q) : start d q (j.val+1) ≤ d := by
  rw [start_le qp,Nat.mul_comm d q]
  exact Nat.mul_le_mul_right d j.isLt

theorem start_incr (qp : 0 < q) (qd : q ≤ d) (j : ℕ) :
    start d q j < start d q (j+1) := by
  rw [← not_le,start_le qp,not_le,Nat.add_mul,one_mul]
  exact (start_bounds qp j).2.trans_le (Nat.add_le_add_left qd _)

theorem width_bounds (qp : 0 < q) (qd : q ≤ d) (j : ℕ) :
    d < (width d q j+1)*q ∧ width d q j*q < d+q := by
  have one := start_bounds (d:=d) qp j
  have two := start_bounds (d:=d) qp (j+1)
  have := Nat.mul_le_mul_right q (start_incr qp qd j).le
  rw [Nat.add_mul,one_mul] at two
  rw [Nat.add_mul,one_mul,width,Nat.sub_mul]
  omega

theorem balanced (qp : 0 < q) (qd : q ≤ d) (i j : ℕ) :
    width d q i ≤ width d q j+1 := by
  have low := (width_bounds qp qd j).1
  have high := (width_bounds qp qd i).2
  by_contra! h
  have := Nat.mul_le_mul_right q h
  rw [Nat.succ_mul] at this
  omega

theorem contains (qp : 0 < q) (i : Fin d) (j : ℕ) :
    start d q j ≤ i.val ∧ i.val < start d q (j+1) ↔ i.val*q/d=j := by
  have dp : 0 < d := i.val.zero_le.trans_lt i.isLt
  rw [← not_le (a:=start d q (j+1)),start_le qp,start_le qp,not_le]
  constructor
  · exact fun h => Nat.div_eq_of_lt_le h.1 h.2
  intro h
  exact ⟨(Nat.le_div_iff_mul_le dp).mp h.ge,
    (Nat.div_lt_iff_lt_mul dp).mp (by omega)⟩

theorem block_unique (qp : 0 < q) (i : Fin d) :
    ∃! j : Fin q, start d q j.val ≤ i.val ∧ i.val < start d q (j.val+1) := by
  have dp : 0 < d := i.val.zero_le.trans_lt i.isLt
  have low : i.val*q/d < q := by
    rw [Nat.div_lt_iff_lt_mul dp,Nat.mul_comm q d]
    exact Nat.mul_lt_mul_of_pos_right i.isLt qp
  exact ⟨⟨_,low⟩,(contains qp i _).mpr rfl,fun _ e => Fin.ext ((contains qp i _).mp e).symm⟩

theorem width_budget (rp : 0 < r) (ur : r ≤ u) (ud : u < r*d) (j : ℕ) :
    (u+1)*width d (u/r) j ≤ 4*r*d := by
  have qp := (Nat.one_le_div_iff rp).mpr ur
  have qd := (Nat.div_lt_iff_lt_mul rp).mpr (show u < d*r by rwa [Nat.mul_comm])
  have uq := (Nat.succ_le_of_lt (Nat.lt_mul_div_succ u rp)).trans
    (Nat.mul_le_mul_left r (show u/r+1 ≤ 2*(u/r) by omega))
  have small := (width_bounds qp qd.le j).2.le.trans (show d+u/r ≤ 2*d by omega)
  calc
    _ ≤ r*(2*(u/r))*width d (u/r) j := Nat.mul_le_mul_right _ uq
    _ = r*2*(width d (u/r) j*(u/r)) := by ring
    _ ≤ r*2*(2*d) := Nat.mul_le_mul_left _ small
    _ = _ := by ring

end ModularGame.Ranks
