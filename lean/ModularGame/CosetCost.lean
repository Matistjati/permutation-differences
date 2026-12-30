import ModularGame.Sampling

/-!
# A global O(nL) estimate for small cosets

At subgroup order at most L², use the usual inverse-pair count
until n/L holes remain. Even an arbitrary pair then costs at most
2L² by confinement. No coset partition or local padding is needed.
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]
  {x : I → G} {M : Matching I G} {A : Finset I} {c : ℝ} {D n L m : ℕ}

theorem allowance_upper (lp : 0 < L) (le : L ≤ n) (cap : D ≤ 2*L^2) :
    allowance n D (n ⌈/⌉ L) m ≤ ((5*n*L:ℕ):ℝ) := by
  let r := n ⌈/⌉ L
  have pos := Few.ceil_pos lp (lp.trans_le le)
  have tail : D * min m r ≤ 4*n*L := by
    refine (Nat.mul_le_mul cap (min_le_right _ _)).trans ?_
    have hr : r*L ≤ n+n := (Few.ceil_upper n L).trans (Nat.add_le_add_left le n)
    linarith [Nat.mul_le_mul_left L hr]
  have front : (n:ℝ)^2/r ≤ ((n*L:ℕ):ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr pos)]
    have e : n^2 ≤ n*L*r := by
      have h : n ≤ r*L := Few.ceil_lower lp n
      linarith [Nat.mul_le_mul_left n h]
    exact_mod_cast e
  have join : ((4*n*L:ℕ):ℝ) + ((n*L:ℕ):ℝ) = ((5*n*L:ℕ):ℝ) := by push_cast; ring
  rw [← join,allowance]
  refine (sub_le_self _ (by positivity)).trans (add_le_add ?_ front)
  exact_mod_cast tail

theorem Sample.coset_bound (tree : Sample x A M c) (ok : M.Valid x) (sub : M.used ⊆ A)
    (lp : 0 < L) (le : L ≤ Fintype.card G)
    {K : AddSubgroup G} {a : G} (small : Nat.card K ≤ L^2) (inside : ∀ i ∈ A, x i-a ∈ K) :
    c ≤ ((5*Fintype.card G*L:ℕ):ℝ) := by
  have cap : ∀ N : Matching I G, N.Valid x → N.used ⊆ A →
      ∀ i p, N.toll x i p ≤ 2 * Nat.card K :=
    fun N valid contained _ _ => path_cosets valid (fun i hi => inside i (contained hi)) _ _
  exact (tree.bound ok sub cap (Few.ceil_pos lp Fintype.card_pos)).trans
    (allowance_upper lp le (Nat.mul_le_mul_left _ small))

def Realization (x : I → G) (A : Finset I) (N : Matching I G) (z : ℕ) :=
  ∃ c, Sample x A (empty I G) c ∧ Exec x (empty I G) N z ∧ N.used = A ∧ (z:ℝ) ≤ c

theorem coset_realize (lt : A.card < Fintype.card G) (lp : 0 < L) (le : L ≤ Fintype.card G)
    {K : AddSubgroup G} {a : G} (small : Nat.card K ≤ L^2) (inside : ∀ i ∈ A, x i-a ∈ K) :
    ∃ N z, Realization x A N z ∧ N.Valid x ∧ N.used = A ∧ z ≤ 5*Fintype.card G*L := by
  obtain ⟨c,tree⟩ := sample_exists (empty_valid x) (empty_subset _) lt
  obtain ⟨N,z,run,ok,eq,work⟩ := tree.trace (empty_valid x)
  have cost := tree.coset_bound (empty_valid x) (empty_subset _) lp le small inside
  exact ⟨N,z,⟨c,tree,run,eq,work⟩,ok,eq,Nat.cast_le.mp (work.trans cost)⟩

end ModularGame.Matching
