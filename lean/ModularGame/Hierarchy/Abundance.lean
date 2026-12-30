import ModularGame.Hierarchy.Allowance

/-!
# Active mass

The same lower bound on visits holds during the preliminary and
all halving phases. We use integer inequalities to retain strict
control of the number of unassigned visits.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy
open Few

def cutoff (e L : ℕ) := e ⌈/⌉ (3*L)

variable {e L D r : ℕ}

theorem cutoff_bounds (ep : 0 < e) (lp : 0 < L) :
    0 < cutoff e L ∧ e ≤ 3*L*cutoff e L ∧ 3*L*(cutoff e L-1) < e := by
  have pos : 0 < 3*L := by positivity
  have nonzero : 0 < cutoff e L := ceil_pos pos ep
  refine ⟨nonzero,(ceilDiv_le_iff_le_mul pos).mp le_rfl,?_⟩
  apply lt_of_not_ge
  intro le
  have : cutoff e L ≤ cutoff e L-1 := (ceilDiv_le_iff_le_mul pos).mpr le
  omega

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Profile G L} {M : State G}

theorem Limit.individual (limit : Limit P D M) {d : G} (inside : d ∈ P.Y)
    (rp : 2 ≤ r) (active : r ≤ M.gap (P.allow D) d) :
    Fintype.card G * (M.gap (P.allow D) d - (r-1)) ≤ D*L*M.count d := by
  have small : M.gap (P.allow D) d ≤ M.count d := Nat.sub_le _ _
  rcases limit d with cap|⟨init,_⟩
  · have lower : P.f d ≤ M.count d := (P.base D d).trans (by
      unfold State.gap at active
      omega)
    have cost : P.h * (M.gap (P.allow D) d - (r-1)) ≤ D*P.f d := by
      have low := ceil_lower P.hp (D*P.f d)
      have high := ceil_upper (2*D*P.f d) P.h
      rw [mul_assoc 2 D] at high
      simp only [Profile.allow,Profile.extra,ite_eq_left inside] at cap
      let g := M.gap (P.allow D) d - (r-1)
      have step : g + (D*P.f d) ⌈/⌉ P.h + 1 ≤ (2*D*P.f d) ⌈/⌉ P.h := by
        unfold g
        simp only [State.gap,Profile.allow,Profile.extra,ite_eq_left inside] at active ⊢
        by_cases few : M.count d < P.f d + (D*P.f d) ⌈/⌉ P.h + (r-1)
        · omega
        omega
      have bound := Nat.mul_le_mul_right P.h step
      rw [add_mul,add_mul,one_mul,mul_assoc 2 D] at bound
      rw [mul_comm P.h]
      change g*P.h ≤ _
      omega
    calc
      _ ≤ P.h * L * (M.gap (P.allow D) d - (r-1)) :=
        Nat.mul_le_mul_right _ P.frequent
      _ = P.h * (M.gap (P.allow D) d - (r-1)) * L := by ring
      _ ≤ D * M.count d * L := Nat.mul_le_mul_right _ (cost.trans (Nat.mul_le_mul_left _ lower))
      _ = _ := by ring
  subst D
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  exact ((Nat.sub_le _ _).trans small).trans (Nat.le_mul_of_pos_left _ P.lp)

theorem Limit.mass (limit : Limit P D M) (rp : 2 ≤ r) :
    Fintype.card G * M.error (P.allow D) ≤ Fintype.card G * L * (r-1) +
      D*L*(M.active (P.allow D) r).card := by
  let g := P.allow D
  let n := Fintype.card G
  let a (d : G) := if r ≤ M.gap g d then M.count d else 0
  have line (d : G) (hd : d ∈ P.Y) :
      n * M.gap g d ≤ n * (r-1) + D*L*a d := by
    unfold a
    split
    next active =>
      have le := limit.individual hd rp active
      rw [Nat.mul_sub] at le
      unfold n g
      omega
    next inactive =>
      exact (Nat.mul_le_mul_left n (show M.gap g d ≤ r-1 by omega)).trans
        (Nat.le_add_right _ _)
  have size := sum_le_sum line
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at size
  have active : (∑ d, a d) = (M.active g r).card := by
    have eq := active_sum g r (Subset.refl M.S)
    rw [inter_eq_right.mpr (show M.active g r ⊆ M.S from filter_subset _ _)] at eq
    exact eq.symm
  rw [limit.reduce]
  apply size.trans
  apply Nat.add_le_add
  · rw [show Fintype.card G * L * (r-1) = L * (n * (r-1)) by unfold n; ring]
    exact Nat.mul_le_mul_right _ P.small
  apply Nat.mul_le_mul_left
  rw [← active]
  exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem Limit.abundance (limit : Limit P D M) (ep : 0 < M.error (P.allow D))
    (rp : 2 ≤ cutoff (M.error (P.allow D)) L) :
    let e := M.error (P.allow D)
    let r := cutoff e L
    let T := D*(M.active (P.allow D) r).card
    2*Fintype.card G*e ≤ 3*T*L ∧ 2*Fintype.card G*(r-1) < T := by
  intro e r T
  have bound := limit.mass rp
  have strict := Nat.mul_lt_mul_of_pos_left (cutoff_bounds ep P.lp).2.2
    (Fintype.card_pos (α:=G))
  change Fintype.card G * e ≤ Fintype.card G * L * (r-1) + D*L*(M.active (P.allow D) r).card at bound
  change Fintype.card G * (3*L*(r-1)) < Fintype.card G * e at strict
  have lo : 2*Fintype.card G*e ≤ 3*T*L := by
    unfold T
    linarith
  refine ⟨lo,lt_of_mul_lt_mul_right (a:=3*L) ?_ (Nat.zero_le _)⟩
  linarith

end ModularGame.Hierarchy
