import ModularGame.Blocking.Potential

/-!
# Comparing capacities on links

An input witness may include circulations, even with more than its
value on a single link. Lowering the positive link capacities to the
requested value preserves every cut inequality.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {r : ℕ} {a : Arc G → ℕ}

structure Reference (N : Data G) (r : ℕ) (a : Arc G → ℕ) : Prop where
  bounded : ∀ e, a e ≤ N.cap e
  amount : a back = r
  conserved : ∀ v, (∑ e, if head N.σ e = v then a e else 0) =
    ∑ e, if tail e = v then a e else 0

theorem reference (h : N.Valid r a) (limit : r ≤ N.F) : Reference N r a :=
  ⟨fun e => (h.bounded e).trans (N.cap_mono limit e), h.forced _ rfl, h.conserved⟩

namespace Reference
variable (h : Reference N r a)
include h

theorem ordinary (z : Vertex G → ℤ) :
    ∑ e ∈ univ.erase back, (a e:ℤ)*diff N z e = r*(z sink-z source) := by
  have zero : test N a z = 0 := by
    unfold test diff
    simp only [mul_sub,sum_sub_distrib]
    rw [evaluate,evaluate,sub_eq_zero]
    exact sum_congr rfl fun v _ => by rw [h.conserved v]
  have eq := add_sum_erase (univ : Finset (Arc G))
    (fun e => (a e:ℤ)*diff N z e) (mem_univ back)
  change _ = test N a z at eq
  rw [zero,h.amount,show diff N z back = z source-z sink by rfl] at eq
  linarith

theorem lower_cap (e : Arc G) :
    a e ≤ (N.net r).cap e ∨ r ≤ (N.net r).cap e := by
  have high := h.bounded e
  rcases e with _|_|_|_|⟨q,g⟩
  · exact .inr le_rfl
  · exact .inl high
  · exact .inl high
  · exact .inl high
  simp only [Data.net,Data.cap,Long.graph,Long.caps] at high ⊢
  split at high <;> simp_all only [ite_true,ite_false,le_refl,or_true,true_or]

theorem cut (W : Finset (Vertex G)) (hs : source ∈ W) (ht : sink ∉ W) :
    r ≤ (N.net r).upper W := by
  let z : Vertex G → ℤ := fun v => if v ∈ W then 0 else 1
  let u := fun e => if tail e ∈ W ∧ head N.σ e ∉ W then (N.net r).cap e else 0
  change r ≤ ∑ e, u e
  by_contra! small
  have ub (e : Arc G) := (single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans_lt small
  have point (e : Arc G) : (a e:ℤ)*diff N z e ≤ u e := by
    by_cases cut : tail e ∈ W ∧ head N.σ e ∉ W
    · have low := ub e
      simp only [u,ite_eq_left cut] at low
      have bound := (h.lower_cap e).resolve_right (not_le.mpr low)
      simpa [u,z,diff,cut.1,cut.2] using bound
    have le : diff N z e ≤ 0 := by
      unfold diff z
      split <;> split <;> first | omega | exact (cut ⟨by assumption,by assumption⟩).elim
    exact (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) le).trans
      (Int.natCast_nonneg _)
  have bound := (sum_le_sum (s:=univ.erase back) (fun e _ => point e)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun e _ _ => Int.natCast_nonneg (u e)))
  rw [h.ordinary,← Nat.cast_sum] at bound
  simp only [z,ite_eq_right ht,ite_eq_left hs,sub_zero,mul_one] at bound
  exact (not_le.mpr small) (by exact_mod_cast bound)

theorem tighten : ∃ f, N.Valid r f := by
  apply Network.circulation
  intro W
  rw [show (N.net r).lower W = _ from Long.lower N.s N.D r N.B N.C N.σ W]
  split
  next ok => exact h.cut W ok.2 ok.1
  exact Nat.zero_le _

end Reference
end ModularGame.Blocking
