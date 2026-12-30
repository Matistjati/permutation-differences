import ModularGame.Blend

/-!
# The fast construction in the finite charge model

The assembly uses the proved blending trace. The dense support condition
is available unconditionally in the cyclic version.
-/
open Finset
noncomputable section
namespace ModularGame

/-- An explicit universal envelope for the charges. -/
def fastBudget (n L : ℕ) := 30000000000 * n * L * (Nat.log 2 n + 1)^2

theorem fast_cost {n L : ℕ} (size : CubeScale n L) :
    8*n + Dense.totalUnit n L + Blend.cost n L +
      Blend.maximumMissed n L * (n+1) + Sparse.totalUnit n L ≤ fastBudget n L := by
  let k := Nat.log 2 n + 1
  let U := n*L*k^2
  have pl := size.pos
  have pn : 0 < n := (Nat.pow_pos pl : 0 < L^3).trans_le size.low
  have pk : 0 < k := Nat.succ_pos _
  have small : n*L*k ≤ U := by
    exact Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_of_pos_right _ pk)
  have base : n*L ≤ U := (Nat.le_mul_of_pos_right _ pk).trans small
  have nn : n ≤ U := (Nat.le_mul_of_pos_right _ pl).trans base
  have d : Dense.totalUnit n L ≤ 110592*U := by
    calc
      _ = 110592*(n*L*k) := by unfold Dense.totalUnit k; ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have b : Blend.cost n L ≤ 4*U := by
    have := size.fourth
    rw [Blend.cost, mul_assoc 2]
    omega
  have missed : Blend.maximumMissed n L * (n+1) ≤ 60*U := by
    calc
      _ ≤ Blend.maximumMissed n L * (2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 60*(n*L*k) := by unfold Blend.maximumMissed Blend.depth k; ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have s : Sparse.totalUnit n L ≤ 28160000034*U := by
    have h : Sparse.totalUnit n L = 28160000000*U + 34*(n*L) := by
      unfold Sparse.totalUnit Sparse.stageUnit Sparse.roundUnit U k
      ring
    omega
  have eq : fastBudget n L = 30000000000*U := by unfold fastBudget U k; ring
  omega

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype I] [Fintype G]
  [DecidableEq I] {x : I → G} {L : ℕ}

/-- The bound for an arbitrary indexed abelian group, given the dense
windows. All remaining mathematical subroutines are proved in this library. -/
theorem fast_of_windows (size : CubeScale (Fintype.card G) L)
    (card : Fintype.card I = Fintype.card G) (windows : Dense.Windows x L)
    (zero : ∑ i, x i = 0) :
    ∃ (N : Matching I G) (z : ℕ), Assembly.Build (Blend.blender card x L) N z ∧
      z ≤ fastBudget (Fintype.card G) L ∧
      ∃ a b : I ≃ G, (∀ i, x i = a i + b i) ∧
        ∀ i ∈ N.used, a i = N.dest x i ∧ b i = -N.src i := by
  obtain ⟨N,z,run,cost,p,q,good,keep⟩ :=
    Assembly.construct (Blend.blender card x L) windows size card zero
  refine ⟨N,z,run,cost.trans (fast_cost size),q,p.trans (Equiv.neg G),?_,?_⟩
  · intro i
    change x i = q i + -p i
    rw [← sub_eq_add_neg, good]
  · intro i hi
    exact ⟨(keep i hi).2,congrArg Neg.neg (keep i hi).1⟩

theorem cyclic_card (n : ℕ) [NeZero n] : Fintype.card (Fin n) = Fintype.card (ZMod n) := by
  rw [Fintype.card_fin,ZMod.card]

/-- End-to-end cyclic result. The proof returns the scale, the trace,
its aggregate charge, and an ordered sum witness for every nonzero n. -/
theorem fast_cyclic {n : ℕ} [NeZero n] (x : Fin n → ZMod n) (zero : ∑ i, x i = 0) :
    ∃ (L : ℕ) (N : Matching (Fin n) (ZMod n)) (z : ℕ),
      CubeScale n L ∧ Assembly.Build (Blend.blender (cyclic_card n) x L) N z ∧
      z ≤ fastBudget n L ∧
      ∃ a b : Fin n ≃ ZMod n, (∀ i, x i = a i + b i) ∧
        ∀ i ∈ N.used, a i = N.dest x i ∧ b i = -N.src i := by
  obtain ⟨L, size⟩ := cube_scale_exists (NeZero.pos n)
  have size' : CubeScale (Fintype.card (ZMod n)) L := by rwa [ZMod.card]
  obtain ⟨N,z,run,work,result⟩ :=
    fast_of_windows size' (cyclic_card n) (Dense.cyclic_windows x size) zero
  exact ⟨L,N,z,size,run,by rwa [ZMod.card] at work,result⟩

end ModularGame
