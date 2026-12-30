import ModularGame.Template.Targets

/-!
# A stock of disjoint ordered templates outside the held pool

The argument counts occurrences, never the number of different
deficits. An immediate change spends no first labels.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M N : State G} {X B : Finset G}

omit [AddCommGroup G] in
theorem total_freq {J : Type*} (S : Finset J) (x : J → G) :
    (∑ d, freq S x d) = S.card := by
  rw [show (∑ d, freq S x d) = _ from sum_card_fiberwise_eq_card_filter S univ x]
  simp

theorem deficits (P : Problem G) (M : State G) :
    (∑ d, (P.g d-M.count d)) = M.holes + M.error P.g := by
  have eq : (∑ d, (P.g d + M.gap P.g d)) =
      ∑ d, (M.count d + (P.g d-M.count d)) :=
    sum_congr rfl fun d _ => by unfold State.gap; omega
  rw [sum_add_distrib,sum_add_distrib,P.total,show (∑ d,M.count d) = M.S.card from
    total_freq M.S M.label] at eq
  have := card_le_univ M.S
  unfold State.holes State.error
  omega

def Held (P : Problem G) (M : State G) (X : Finset G) :=
  ∀ d, freq X id d ≤ P.g d - M.count d

theorem left (h : Held P M X) :
    (∑ d, (P.g d-M.count d-freq X id d)) + X.card = M.holes + M.error P.g := by
  rw [← deficits,← total_freq X id,← sum_add_distrib]
  exact sum_congr rfl fun d _ => Nat.sub_add_cancel (h d)

theorem fill_rows {r D : ℕ} (f : G → ℕ) (enough : r*D ≤ ∑ d, f d) :
    ∃ x : Fin r → ℕ → G, ∀ d, (∑ i, freq (range D) (x i) d) ≤ f d := by
  induction r generalizing f with
  | zero => exact ⟨fun _ _ => 0,by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at enough
    obtain ⟨y,hy⟩ := supply (D:=D) f (by omega)
    have spare : (∑ d, (f d-freq (range D) y d)) + D = ∑ d, f d := by
      conv_lhs => rhs; rw [← card_range D,← total_freq (range D) y]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun d _ => Nat.sub_add_cancel (hy d)
    obtain ⟨x,hx⟩ := ih (fun d => f d-freq (range D) y d) (by omega)
    refine ⟨Fin.cases y x,fun d => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ]
    have := hy d
    have := hx d
    omega

abbrev Words (P : Problem G) (M : State G) := Fin (quota P M) → ℕ → G

theorem words (ok : Within P M) (alive : P.L < M.error P.g)
    (held : Held P M X) (size : X.card = P.p) :
    ∃ x : Words P M, Stock M P.g X P.D x := by
  have le := (quota_bounds alive).2.2.2
  have free := left held
  have small := P.pool_le.trans ok.low
  obtain ⟨x,hx⟩ := fill_rows (r:=quota P M) (D:=P.D)
    (fun d => P.g d - M.count d - freq X id d) (by omega)
  exact ⟨x,fun d => by have := hx d; have := held d; omega⟩

theorem Held.local_step {I : Type*} [DecidableEq I] [Fintype I] {D r : ℕ}
    {x : I → ℕ → G} {a : Core I G} {Q : Block} (stock : Stock M P.g X D x)
    (sub : Q ⊆ range D) (step : Local M N P.g r (path M.σ x D a) Q) : Held P N X := by
  let p := path M.σ x D a
  let J := keep M p Q
  have included := (keep_sub M p Q).trans sub
  intro d
  have eq := step.operation.changed.count (x:=x a.1) (fun i hi =>
    traversal M.σ (x a.1) a.2 (mem_range.mp (included hi))) d
  have pay : freq J (x a.1) d ≤ ∑ i, freq (range D) (x i) d :=
    (card_le_card (filter_subset_filter (fun j => x a.1 j=d) included)).trans
      (single_le_sum (f:=fun i => freq (range D) (x i) d) (fun _ _ => Nat.zero_le _)
        (mem_univ a.1))
  have := stock d
  unfold J p at pay
  omega

theorem inputs {x : Words P M} (ok : Within P M) (alive : P.L < M.error P.g)
    (targets : Targets P M B) (size : X.card = P.p) (stock : Stock M P.g X P.D x)
    (prep : Prepared (unused M) X P.W) :
    Inputs M P.g B X x P.D (quota P M) P.W P.A P.w := by
  exact ⟨stock,targets.active,prep,by rw [size]; exact P.small,targets.enough ok alive,
    targets.cap ok alive,Fintype.card_fin _,(quota_bounds alive).1,P.log,P.logPos,
    Nat.mul_pos (by decide) P.zp⟩

end ModularGame.Template
