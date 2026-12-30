import ModularGame.Excess

/-!
# Correcting a partial matching with too many copies

Each trade decreases excess by one and costs at most nH/(m e)
in the path metric with a unit overhead. A harmonic charge covers
all trades while the number of holes stays constant.
-/
open Finset
noncomputable section
namespace ModularGame.Retire
open Few

theorem price {n H a c m e : ℕ} (np : 0 < n) (an : a ≤ n)
    (many : n*e ≤ H*a) (work : n*m + c*(m*a) ≤ n^2) :
    (1+c)*m*e ≤ n*H := by
  have bound : (1+c)*m*a ≤ n^2 := by
    have le := Nat.mul_le_mul_right m an
    linarith
  apply Nat.le_of_mul_le_mul_right _ np
  have x := Nat.mul_le_mul_left ((1+c)*m) many
  have y := Nat.mul_le_mul_right H bound
  linarith

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G] [DecidableEq I]
  {x : I → G} {U : Finset I} {M N : Matching I G} {H : ℕ}

structure Step (x : I → G) (U : Finset I) (M N : Matching I G) (c : ℕ) : Prop where
  trade : ∃ i ∈ eligible x U M.used, ∃ j ∈ U, ∃ h,
    j ∉ M.used ∧ amount x M.used (x j) < amount x U (x j) ∧
    Trade.Exchange M N x i j h c ∧ N.used = insert j (M.used.erase i)
  valid : N.Valid x
  same : N.used.card = M.used.card
  less : excess x U N.used + 1 = excess x U M.used

theorem step (size : U.card = Fintype.card G) (ok : M.Valid x) (pos : 0 < M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) (bad : 0 < excess x U M.used) :
    ∃ N c, Step x U M N c ∧ Bounded x U N.used (Fintype.card G) H ∧
      (1+c)*M.holes.card*excess x U M.used ≤ Fintype.card G*H := by
  have small : M.used.card < U.card := by
    rw [size]
    rw [ok.card_holes] at pos
    omega
  obtain ⟨j,hj,fresh,missing⟩ := shortage x small
  have ap : 0 < (eligible x U M.used).card :=
    Nat.pos_of_mul_pos_left ((Nat.mul_pos Fintype.card_pos bad).trans_le bound.many)
  have sub : eligible x U M.used ⊆ M.used := filter_subset _ _
  obtain ⟨i,hi,N,h,c,trade,valid,used,work⟩ := Trade.cheap ok sub fresh pos ap
  obtain ⟨next,less,same⟩ := reduce hi fresh missing used bound
  exact ⟨N,c,⟨⟨i,hi,j,hj,h,fresh,missing,trade,used⟩,valid,same,less⟩,next,
    price Fintype.card_pos ((card_le_card sub).trans ok.card_used_le) bound.many work⟩

inductive Trades (x : I → G) (U : Finset I) : Matching I G → Matching I G → ℕ → Prop
  | done {M : Matching I G} (clean : excess x U M.used = 0) : Trades x U M M 0
  | next {M N P : Matching I G} {c z : ℕ} (one : Step x U M N c)
      (later : Trades x U N P z) : Trades x U M P (1+c+z)

theorem correct {M : Matching I G} (size : U.card = Fintype.card G) (ok : M.Valid x)
    (pos : 0 < M.holes.card) (bound : Bounded x U M.used (Fintype.card G) H) :
    ∃ N z, Trades x U M N z ∧ N.Valid x ∧ N.used.card = M.used.card ∧
      (∀ d, amount x N.used d ≤ amount x U d) ∧
      ((z*M.holes.card:ℕ):ℝ) ≤ credit (Fintype.card G*H) (excess x U M.used) := by
  by_cases good : excess x U M.used = 0
  · exact ⟨M,0,.done good,ok,rfl,clean good,by simp [good,credit]⟩
  have bad := Nat.pos_of_ne_zero good
  obtain ⟨K,c,one,next,work⟩ := step size ok pos bound bad
  have same : K.holes.card = M.holes.card := by
    rw [one.valid.card_holes,one.same,ok.card_holes]
  obtain ⟨N,z,run,valid,count,le,cost⟩ :=
    correct size one.valid (by rwa [same]) next
  refine ⟨N,_,.next one run,valid,count.trans one.same,le,?_⟩
  rw [same] at cost
  have charge := pay (a:=Fintype.card G*H) bad one.less
    (by rw [mul_one]; exact work : (1+c)*M.holes.card*excess x U M.used ≤ Fintype.card G*H*1)
  rw [Nat.add_mul,Nat.cast_add]
  exact (add_le_add le_rfl cost).trans charge
termination_by excess x U M.used
decreasing_by have := one.less; omega

theorem total {w L : ℕ} (size : U.card = Fintype.card G) (ok : M.Valid x)
    (big : Fintype.card G < 2^w) (wp : 0 < w) (lp : 0 < L) (lo : L ≤ M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) :
    ∃ N z, Trades x U M N z ∧ N.Valid x ∧ N.used.card = M.used.card ∧
      (∀ d, amount x N.used d ≤ amount x U d) ∧ z*L ≤ 2*(Fintype.card G*H)*w := by
  obtain ⟨N,z,run,valid,count,le,cost⟩ := correct size ok (lp.trans_le lo) bound
  have lim := (excess_le x U M.used).trans (ok.card_used_le.trans big.le)
  have h := cost.trans (credit_bound wp lim _)
  have e : z*M.holes.card ≤ 2*(Fintype.card G*H)*w := by exact_mod_cast h
  exact ⟨N,z,run,valid,count,le,(Nat.mul_le_mul_left _ lo).trans e⟩

end ModularGame.Retire
