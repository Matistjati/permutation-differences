import ModularGame.FewCost

/-!
# Counted traces for the few-value construction

The trace distinguishes runs using a supplied reserve, runs with
a concentrated core and the elementary fallback. Each constructor
ties the two output permutations to the realized indices. The
counters are successful batches and the sum of the recorded charges.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Retire

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {n L u w : ℕ}

inductive Run (x : I → G) (L u w : ℕ) (a b : I ≃ G) : ℕ → ℕ → Prop
  | supplied {A E : Finset I} {F : Finset G} {B : ℕ} {p : Fin B → G}
      {M : Matching (I ⊕ Fin B) G} {i k z t c : ℕ}
      (count : A.card = B+u) (size : A.card ≤ reserveCap u w) (stock : Stock x A E F L u w)
      (pad : Padded x univ (univ.image x) p (Fintype.card G) u)
      (first : Block.Realized (augmented x p) (original B A)ᶜ L 1 w M i)
      (endgame : Construction x p A F L u w M a b k z t c) :
      Run x L u w a b k (i+z+t+c)
  | concentrated {V A : Finset I} {B : ℕ} {p : Fin B → G}
      {M : Matching (I ⊕ Fin B) G} {i t c : ℕ}
      (count : A.card = B+L) (size : B ≤ exceptionCap u w) (core : Restricted x V L u)
      (pad : Padded x univ (V.image x) p (Fintype.card G) u)
      (support : (original B A)ᶜ.image (augmented x p) ⊆ V.image x)
      (first : Direct (augmented x p) (original B A)ᶜ M i)
      (ok : Prefix x p A M) (endgame : Finish x p M a b t c) :
      Run x L u w a b 0 (i+t+c)
  | elementary {A : Finset I} {M : Matching I G} {i : ℕ}
      (tree : Matching.Realization x A M i) (ok : M.Valid x) (last : M.pending.card = 1)
      (assigned : ∀ j ∈ M.used, a j = M.dest x j ∧ b j = -M.src j) :
      Run x L u w a b 0 i

def Solution (x : I → G) (L u w : ℕ) :=
  ∃ (a b : I ≃ G) (k c : ℕ), Run x L u w a b k c ∧ (∀ j, x j = a j + b j) ∧
    k ≤ 2^115*L*w^11 ∧ c ≤ 2^122*Fintype.card G*L*w^13

theorem fallback (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (lp : 0 < L) (wp : 0 < w)
    (small : Fintype.card G ≤ 2*(32*L*w^6)^2) : Solution x L u w := by
  let n := Fintype.card G
  let r := min n (32*L*w^6)
  have np : 0 < n := Fintype.card_pos
  have rp : 0 < r := by unfold r; positivity
  have le : n ≤ 2*r^2 := by
    rcases le_total n (32*L*w^6) with a | b
    · rw [show r = n from min_eq_left a]
      exact (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans (by omega)
    rw [show r = 32*L*w^6 from min_eq_right b]
    exact small
  have ip : 0 < Fintype.card I := by rw [size]; exact np
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ip
  have lt : (univ.erase i).card < Fintype.card G := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨c,tree⟩ := Matching.sample_exists (Matching.empty_valid x) (empty_subset _) lt
  have cap : ∀ N : Matching I G, N.Valid x → N.used ⊆ univ.erase i →
      ∀ j p, N.toll x j p ≤ n :=
    fun _ ok _ _ _ => Matching.toll_le.trans ok.card_used_le
  have avg := (tree.bound (Matching.empty_valid x) (empty_subset _) cap (ceil_pos rp np)).trans
    (Matching.allowance_upper rp (min_le_left _ _) le)
  obtain ⟨M,z,run,ok,eq,work⟩ := tree.trace (Matching.empty_valid x)
  have last : M.pending = {i} := by ext j; simp [Matching.pending,eq]
  obtain ⟨p,q,diff,keep⟩ := ok.finish size last zero
  have assigned : ∀ j ∈ M.used, q j = M.dest x j ∧ (p.trans (Equiv.neg G)) j = -M.src j :=
    fun j hj => ⟨(keep _ hj).2,congrArg Neg.neg (keep _ hj).1⟩
  refine ⟨q,p.trans (Equiv.neg G),0,z,.elementary ⟨c,tree,run,eq,work⟩ ok
    (by rw [last,card_singleton]) assigned,?_,Nat.zero_le _,?_⟩
  · intro j
    change x j = q j + -p j
    rw [← sub_eq_add_neg,diff]
  · have cost : z ≤ 5*n*r := Nat.cast_le.mp (work.trans avg)
    have h : r ≤ 32*L*w^13 := (min_le_right _ _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right wp (by decide : 6 ≤ 13)))
    change z ≤ 2^122*n*L*w^13
    linarith [Nat.mul_le_mul_left n h]

theorem solution (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (s : Stage (Fintype.card G) L u u)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (few : (univ.image x).card ≤ u) :
    Solution x L u w := by
  have wp : 0 < w := by omega
  by_cases room : 6*exceptionCap u w ≤ Fintype.card G
  · rcases initial_reserve x univ big wp s.lp few (s.order_le.trans big.le) with h | h
    · obtain ⟨V,A,B,p,count,bound,r,pad,sub,M,i,a,b,t,c,first,pref,work,last,sol,swap,tail⟩ :=
        direct_solution size zero s big wp few room h
      refine ⟨a,b,0,_,.concentrated count bound r pad sub first pref last,sol,Nat.zero_le _,?_⟩
      have pre : i ≤ 17000*Fintype.card G*L*w^13 := (work.trans (direct_bound s big wp)).trans
        (by gcongr; decide)
      exact combined s wp pre (Nat.zero_le _) (exchange_bound s wp bound swap) tail
    · obtain ⟨A,E,F,B,p,count,bound,stock,pad,M,i,a,b,k,z,t,c,first,work,last,sol,
        batches,prep,swap,tail⟩ := supplied_solution size zero s big wl few h
      obtain ⟨num,cost⟩ := batch_bounds wp batches prep
      have le : B ≤ exceptionCap u w := by unfold exceptionCap; omega
      exact ⟨a,b,k,_,.supplied count bound stock pad first last,sol,num,
        combined s wp (work.trans (block_bound s big wp)) cost (exchange_bound s wp le swap) tail⟩
  exact fallback size zero s.lp wp (fallback_cap s wp (le_of_not_ge room))

theorem scales (large : 32 < L) (lo : (L-1)^4 < n) (hi : n ≤ L^4) :
    Stage n L (n ⌈/⌉ (L^2)) (n ⌈/⌉ (L^2)) := by
  have lp : 0 < L := by omega
  refine rounded large.le lo hi ?_ le_rfl
  by_contra! h
  have upper := (ceil_lower (pow_pos lp 2) n).trans (Nat.mul_le_mul_right _ h)
  have lower := Nat.pow_le_pow_left (by omega : L ≤ 2*(L-1)) 4
  have strict := Nat.mul_lt_mul_of_pos_right large (pow_pos lp 3)
  linarith

theorem few_bound (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (lo : (L-1)^4 < Fintype.card G)
    (hi : Fintype.card G ≤ L^4) (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (few : (univ.image x).card ≤ Fintype.card G ⌈/⌉ (L^2)) :
    Solution x L (Fintype.card G ⌈/⌉ (L^2)) w := by
  by_cases large : 32 < L
  · exact solution size zero (scales large lo hi) big wl few
  have lp : 0 < L := Nat.pos_of_ne_zero (by intro eq; simp [eq] at hi)
  have wp : 0 < w := by omega
  refine fallback size zero lp wp (hi.trans ?_)
  have a : L^2 ≤ 32*L*w^6 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos wp 6))
    rw [sq]
    exact Nat.mul_le_mul_right _ (le_of_not_gt large)
  have b := Nat.pow_le_pow_left a 2
  rw [← pow_mul] at b
  exact b.trans (by omega)

end ModularGame.Few
