import ModularGame.BatchTrial

/-!
# One-batch guarantee for the actual reflection chain

The preparation error bounds the probability that a state admits no
short-path plan with the required gain and reserve usage. The last
independent-label experiment succeeds on at least half the draws for
each such plan.
-/
open Finset
noncomputable section
namespace ModularGame.Append
open Flow.Split Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {D T : Finset G} {R B C K A r b j : ℕ} {a L η ε : ℝ} {M : Matching I G}
  {x : I → G} {S : Finset I}

theorem compare_used {f g : Matching I G → ℝ} (ok : M.Valid x)
    (dom : ∀ N, N.Valid x → N.used = M.used → f N ≤ g N) (steps : ℕ) :
    forecast x f steps M ≤ forecast x g steps M := by
  induction steps generalizing M with
  | zero => exact dom M ok rfl
  | succ p ih =>
    rw [forecast,forecast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro e he
    exact ih (swap_valid ok he) dom

theorem forecast_const (ok : M.Valid x) (pos : 0 < M.holes.card) (c : ℝ) (steps : ℕ) :
    forecast x (fun _ => c) steps M = c := by
  induction steps generalizing M with
  | zero => rfl
  | succ p ih =>
    have child (e : G × G) (he : e ∈ events M) :
        forecast x (fun _ => c) p (swap M x e) = c :=
      ih (swap_valid ok he) (by rwa [swap_size ok he])
    rw [forecast,sum_congr rfl child,sum_const,nsmul_eq_mul,
      mul_comm _ c,mul_div_cancel_right₀ _ (event_pos pos).ne']

variable [DecidableEq I]

open scoped Classical in
def unsuccessful (M : Matching I G) (x : I → G) (D T : Finset G) (S : Finset I)
    (R B C r b : ℕ) : ℝ :=
  if Prepared M x D T S R B C r b then 0 else 1

theorem prepared_tail [Nonempty I] {g : G} {Q : ℕ} (hg : g ∈ D)
    (big : Fintype.card G < 2^j) (lo : D.card ≤ Q) (hi : Q ≤ (Flow.reach D).card)
    (copies : 0 < R) (ratio : (R:ℝ)*D.card ≤ 2*(Q:ℝ)) (lp : (3*(4*j+1):ℕ) ≤ L)
    (exit : 2*L ≤ B) (throughCap : B + 4*(R:ℝ)*(2*L)^3 ≤ C)
    (rp : 0 < r) (ap : 0 ≤ a) (hp : 0 < η) :
    ∃ T ⊆ D, g ∈ T ∧ T.card ≤ 4*j+1 ∧
      ∀ (x : I → G) (M : Matching I G) (S : Finset I) (b steps : ℕ),
      M.Valid x → 2 ≤ M.holes.card → Disjoint M.used S →
      (∀ d ∈ D, b * (4*C+1) ≤ (S.filter (fun i => x i = d)).card) →
      (2 * (bias M.holes.card steps + a))^2 ≤ A →
      Enough (Fintype.card G) M.holes.card D.card R B C K A r →
      forecast x (fun N => unsuccessful N x D T S R B C r b) steps M ≤
        totalError (Fintype.card G) M.holes.card D.card j Q K steps L a η := by
  classical
  obtain ⟨T,sub,mem,sz,tail⟩ := packed_tail (I:=I) (K:=K) (A:=A) hg big lo hi copies
    ratio lp exit throughCap rp ap hp
  refine ⟨T,sub,mem,sz,?_⟩
  intro x M S b steps ok two dis room spectral rate
  apply le_trans _ (tail x M steps ok two spectral rate)
  apply compare_used ok
  intro N valid eq
  unfold unsuccessful lacks
  split_ifs with ready bad bad <;> try norm_num
  obtain ⟨σ,ext⟩ := extension valid
  have prod : Productive N.holes D T R B C r σ := by
    by_contra no
    exact bad ⟨σ,no⟩
  exact (ready (prod.prepared valid ext sub (by rwa [eq]) room)).elim

/-- An arbitrary conditional success probability at least one half
on prepared states gives this one-trial success bound. -/
theorem success_rate (ok : M.Valid x) (pos : 0 < M.holes.card) {steps : ℕ}
    (tail : forecast x (fun N => unsuccessful N x D T S R B C r b) steps M ≤ ε)
    {f : Matching I G → ℝ} (nn : ∀ N, 0 ≤ f N)
    (half : ∀ N, Prepared N x D T S R B C r b → 1 ≤ 2 * f N) :
    (1-ε)/2 ≤ forecast x f steps M := by
  let fail (N : Matching I G) := unsuccessful N x D T S R B C r b
  have dom (N : Matching I G) : 1 ≤ fail N + (f N + f N) := by
    unfold fail unsuccessful
    split
    next ready => linarith [half N ready]
    next => linarith [nn N]
  have bound := forecast_mono x (f:=fun _ => 1) dom M steps
  rw [forecast_const ok pos,forecast_add,forecast_add] at bound
  unfold fail at bound
  linarith

theorem progress_of_tail (ok : M.Valid x) (pos : 0 < M.holes.card)
    (dp : 0 < D.card) {steps : ℕ}
    (tail : forecast x (fun N => unsuccessful N x D T S R B C r b) steps M < 1) :
    Advance M x D S R B C r b := by
  by_contra no
  have dom (N : Matching I G) (valid : N.Valid x) (eq : N.used = M.used) :
      1 ≤ unsuccessful N x D T S R B C r b := by
    unfold unsuccessful
    split
    next ready =>
      have prog := ready.advance dp
      have count : N.holes.card = M.holes.card := by
        rw [valid.card_holes,eq,ok.card_holes]
      unfold Advance Progress target at prog
      rw [eq,count] at prog
      exact (no prog).elim
    next => exact le_rfl
  have one := compare_used (f:=fun _ => 1) ok dom steps
  rw [forecast_const ok pos] at one
  exact tail.not_ge one

end ModularGame.Append
