import ModularGame.Blend.Pivot.Rounds

/-!
# A merge with a bounded integer tableau

For arbitrary positive counts the precision depends on their total.
When the total is at most the group order, one extra bit beyond
the dyadic depth suffices for the input precision parameter.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot

def precision (n q : ℕ) := max (depth n+1) (depth q)

theorem precision_eq {n q : ℕ} (size : q ≤ n) : precision n q = depth n+1 :=
  max_eq_left ((Nat.succ_le_succ (Nat.log_mono_right size)).trans (Nat.le_succ _))

variable {G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  {S : Finset G} {A B C : Equiv.Perm G} {α : ℚ} {q : ℕ}

def Merged (S : Finset G) (A B C : Equiv.Perm G) (α : ℚ) (q : ℕ) :=
  let n := Fintype.card G
  let k := depth n
  let w := precision n q
  ∃ (L : Line (successor A B)) (z : G → ℚ) (R : ℤ),
    Levels L (Blend.columns S A B) w 0 k (fun _ => α) z ∧ R ≠ 0 ∧
    R.natAbs ≤ 2^((2*S.card+1)*w^2) ∧
    (∀ i, ∃ p : ℤ, (R:ℚ)*z i = (p:ℚ) ∧ p.natAbs ≤ R.natAbs) ∧
    L.Rounded (Blend.columns S A B) k (fun _ => α) z ∧
    ∀ i, i ∉ after (successor A B) (ones z) → C i = select A B (ones z) i

theorem Merged.merge (m : Merged S A B C α q) : Merge S A B C α := by
  obtain ⟨L,z,_,_,_,_,_,run,repair⟩ := m
  exact ⟨L,z,run,repair⟩

theorem merge (S : Finset G) (pos : 0 < S.card) (A B : Equiv.Perm G)
    (α : ℚ) (box : InBox α) (init : Over (q:ℤ) α) (nz : 0 < q) :
    ∃ (C : Equiv.Perm G) (loss : G → ℚ), Merged S A B C α q ∧
      (∀ a, 0 ≤ loss a) ∧ (∑ a, loss a) ≤
        10 * (S.card : ℚ) * depth (Fintype.card G) ∧
      ∀ a ∈ S, α*count A a + (1-α)*count B a ≤ count C a + loss a := by
  let n := Fintype.card G
  let w := precision n q
  have cap : (q:ℤ).natAbs ≤ 2^w := by
    rw [Int.natAbs_natCast]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le.trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ (depth q)))
  have pd : 0 < Fintype.card S := by rw [Fintype.card_coe]; exact pos
  have dim : Fintype.card S ≤ 2*n := by
    rw [Fintype.card_coe]
    have h : S.card ≤ n := card_le_univ _
    omega
  obtain ⟨L,u,R,trace,nz',price,rate,run,bounds,eq,few,cross⟩ :=
    balanced (successor A B) (Blend.columns S A B) pd α box (ternary S A B) dim init
      (by exact_mod_cast nz.ne') cap (le_max_left _ _)
  obtain ⟨C,loss,repair,rest⟩ := finish S A B α u bounds eq few cross
  rw [Fintype.card_coe] at price
  exact ⟨C,loss,⟨L,u,R,trace,nz',price,rate,run,repair⟩,rest⟩

end ModularGame.Blend.Pivot
