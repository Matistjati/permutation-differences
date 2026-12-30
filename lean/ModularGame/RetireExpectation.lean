import ModularGame.RetireTree

/-!
# Expected retirement cost

The mean includes all repeated uniform draws needed to sample the
removed occurrences. The next deficit can be chosen adaptively.
-/
open Finset
noncomputable section
namespace ModularGame.Retire
open Few Mixing

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G] [DecidableEq I]
  {x : I → G} {U : Finset I} {M N : Matching I G} {H : ℕ} {j : I} {f : G → G → G}
  {p : G × G} {c : ℝ} {w : ℕ}

theorem scaled_price {n m e a H : ℕ} (mp : 0 < m) (ep : 0 < e) (ap : 0 < a)
    (many : n*e ≤ H*a) : (n:ℝ)^2 / (m*(a:ℝ)) * m ≤ (↑(n*H:ℕ):ℝ)/e := by
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show n^2*m*e ≤ n*H*(m*a) by
    linarith only [Nat.mul_le_mul_right (n*m) many])

theorem credit_last {m : ℕ} (a : ℕ) (mp : 0 < m) :
    (a:ℝ)/m + credit a (m-1) = credit a m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
  rw [credit,credit,sum_range_succ,Nat.succ_sub_one,Nat.cast_succ,add_comm]

omit [DecidableEq I] in
theorem Request.cost (a : Request x U M j f) (ok : M.Valid x) (mp : 0 < M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) :
    Retry.mean (events M) (choices x U M j f) 1 (fun p => Trade.charge M x p) *
      M.holes.card ≤ (↑(Fintype.card G*H:ℕ):ℝ) / excess x U M.used := by
  have sub : eligible x U M.used ⊆ M.used := filter_subset _ _
  have ap : 0 < (eligible x U M.used).card :=
    Nat.pos_of_mul_pos_left ((Nat.mul_pos Fintype.card_pos a.bad).trans_le bound.many)
  exact (mul_le_mul_of_nonneg_right (Trade.retry_mean ok a.pair sub j)
    (Nat.cast_nonneg _)).trans (scaled_price mp a.bad ap bound.many)

theorem Plan.bound (plan : Plan x U M c) (ok : M.Valid x) (mp : 0 < M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) :
    c * M.holes.card ≤ credit (Fintype.card G*H) (excess x U M.used) := by
  induction plan with
  | done clean => simp [clean,credit]
  | @next M j f N c req step _ ih =>
    let e := excess x U M.used
    let B := credit (Fintype.card G*H) (e-1)
    have h (p : G × G) (hp : p ∈ choices x U M j f) :
        c p * M.holes.card ≤ B := by
      obtain ⟨keep,_,one,_⟩ := (step p hp).result req bound
      have same : (N p).holes.card = M.holes.card := by
        rw [one.valid.card_holes,one.same,ok.card_holes]
      have less : excess x U (N p).used = e-1 := by unfold e; have := one.less; omega
      have r := ih p hp one.valid (by rwa [same]) keep
      rw [same,less] at r
      exact r
    have le := Retry.scaled (req.pos ok mp bound) (events M) 1
      (fun p => Trade.charge M x p) h
    exact le.trans ((add_le_add (req.cost ok mp bound) le_rfl).trans
      (credit_last _ req.bad).le)

theorem Plan.expected (plan : Plan x U M c) (ok : M.Valid x) (mp : 0 < M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) (big : Fintype.card G < 2^w)
    (wp : 0 < w) :
    c * M.holes.card ≤ 2*(↑(Fintype.card G*H:ℕ):ℝ)*w := by
  have lim := (excess_le x U M.used).trans (ok.card_used_le.trans big.le)
  exact (plan.bound ok mp bound).trans (credit_bound wp lim _)

theorem expectation (size : U.card = Fintype.card G) (ok : M.Valid x) (mp : 0 < M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) (big : Fintype.card G < 2^w)
    (wp : 0 < w) :
    ∃ c, Plan x U M c ∧ c * M.holes.card ≤ 2*(↑(Fintype.card G*H:ℕ):ℝ)*w := by
  obtain ⟨c,plan⟩ := plan_exists size ok mp bound
  exact ⟨c,plan,plan.expected ok mp bound big wp⟩

end ModularGame.Retire
