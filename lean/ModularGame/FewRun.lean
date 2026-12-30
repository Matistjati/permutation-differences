import ModularGame.Flips

/-!
# From a supplied reserve to the final interval

The trace stores actual flip sequences and their path costs, the
preparation probability, and valid matching updates on prescribed
occurrences. Its counters are the number of successful batches and
the number of successful lookups during their preparations.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {D F : Finset G} {M N Q : Matching I G} {x : I → G} {S A B : Finset I}
  {L u w j c : ℕ}

structure Trial (x : I → G) (D : Finset G) (S : Finset I)
    (L u w : ℕ) (M Q : Matching I G) (j c : ℕ) : Prop where
  ok : M.Valid x
  stage : Stage (Fintype.card G) L u M.holes.card
  large : L ≤ D.card
  reach : u ≤ (Flow.reach D).card
  reserve : Reserve x D S L u M.holes.card w
  unused : Disjoint M.used S
  setup : ∃ V N, Moves D V L u M.holes.card w ∧
    forecast x (failure x D V S L u M.holes.card w) (steps M.holes.card w) M ≤ 1/2 ∧
    Flips x M (steps M.holes.card w) N c ∧ Prepared N x D V S L u M.holes.card w
  work : c ≤ 64*Fintype.card G*w
  outcome : Outcome M Q x D S L u w j

theorem trial [Nonempty I] (ok : M.Valid x) (stage : Stage (Fintype.card G) L u M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (large : L ≤ D.card) (reach : u ≤ (Flow.reach D).card)
    (dis : Disjoint M.used S) (room : Reserve x D S L u M.holes.card w) :
    ∃ Q j c, Trial x D S L u w M Q j c := by
  obtain ⟨V,moves,tail,update⟩ := batch ok stage big wl large reach dis room
  obtain ⟨N,c,run,plan,work⟩ := successful ok stage.mp (by omega) tail
  obtain ⟨valid,keep⟩ := run.valid ok
  obtain ⟨Q,j,outcome⟩ := update N valid keep plan
  exact ⟨Q,j,c,ok,stage,large,reach,room,dis,⟨V,N,moves,tail,run,plan⟩,work,outcome⟩

inductive Rounds (x : I → G) (F : Finset G) (L u w : ℕ) :
    Matching I G → Finset I → Matching I G → Finset I → ℕ → ℕ → Prop
  | done {M : Matching I G} {S : Finset I} (ok : M.Valid x) (dis : Disjoint M.used S)
      (lo : L ≤ M.holes.card) (hi : M.holes.card ≤ 2*L) :
      Rounds x F L u w M S M S 0 0
  | step {M N Q : Matching I G} {S Z : Finset I} {j c k z : ℕ}
      (one : Trial x (available x F S u w) S L u w M Q j c)
      (later : Rounds x F L u w Q (S \ Q.used) N Z k z) :
      Rounds x F L u w M S N Z (1+k) (c+z)

theorem Stock.iterate [Nonempty I] {M : Matching I G} {S : Finset I} (stock : Stock x A B F L u w)
    (start : Stage (Fintype.card G) L u u) (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (ok : M.Valid x) (dis : Disjoint M.used S) (sub : S ⊆ A)
    (lo : L ≤ M.holes.card) (hi : M.holes.card ≤ u)
    (account : Account A S u w M.holes.card) :
    ∃ N Z k z, Rounds x F L u w M S N Z k z ∧ N.Valid x ∧
      L ≤ N.holes.card ∧ N.holes.card ≤ 2*L ∧ Disjoint N.used Z ∧ Z ⊆ S ∧
      A.card ≤ Z.card + budget u w ∧
      (k:ℝ) ≤ credit (factor w * L) M.holes.card ∧ z ≤ k*(64*Fintype.card G*w) := by
  by_cases stop : M.holes.card ≤ 2*L
  · exact ⟨M,S,0,0,.done ok dis lo stop,ok,lo,stop,dis,Subset.rfl,account.spent,
      by simpa only [Nat.cast_zero] using credit_nonneg (factor w * L) M.holes.card,
      Nat.zero_le _⟩
  have stage : Stage (Fintype.card G) L u M.holes.card :=
    ⟨start.large,start.root,start.lower,start.upper,lt_of_not_ge stop,hi⟩
  have wp : 0 < w := by omega
  obtain ⟨large,reach,room⟩ := stock.ready sub account.spent wp stage
  obtain ⟨Q,j,c,one⟩ := trial ok stage big wl large reach dis room
  have next := one.outcome.account ok stage wp large dis account
  obtain ⟨low,less⟩ := one.outcome.decrease ok stage
  have clear : Disjoint Q.used (S \ Q.used) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  obtain ⟨N,Z,k,z,later,valid,last,small,unused,inside,spent,count,work⟩ :=
    stock.iterate start big wl one.outcome.1 clear (sdiff_subset.trans sub)
      low (less.le.trans hi) next
  refine ⟨N,Z,1+k,c+z,.step one later,valid,last,small,unused,
    inside.trans sdiff_subset,spent,?_,?_⟩
  · push_cast
    exact (add_le_add le_rfl count).trans (one.outcome.step ok stage.mp)
  · rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add one.work work
termination_by M.holes.card
decreasing_by exact less

theorem Stock.run [Nonempty I] (stock : Stock x A B F L u w)
    (start : Stage (Fintype.card G) L u u) (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (ok : M.Valid x) (dis : Disjoint M.used A) (initial : M.holes.card = u) :
    ∃ N Z k z, Rounds x F L u w M A N Z k z ∧ N.Valid x ∧
      L ≤ N.holes.card ∧ N.holes.card ≤ 2*L ∧ Disjoint N.used Z ∧ Z ⊆ A ∧
      A.card ≤ Z.card + budget u w ∧
      k ≤ 2*(factor w * L)*w ∧ z ≤ k*(64*Fintype.card G*w) := by
  have wp : 0 < w := by omega
  have le : u ≤ 2^w := by rw [← initial]; exact (card_le_univ _).trans big.le
  have account := start_account A wp le
  have lo : L ≤ M.holes.card := by rw [initial]; exact start.ml
  obtain ⟨N,Z,k,z,run,valid,last,small,unused,inside,spent,count,work⟩ :=
    stock.iterate start big wl ok dis Subset.rfl lo initial.le (by rwa [initial])
  rw [initial] at count
  have bound := count.trans (credit_bound wp le _)
  exact ⟨N,Z,k,z,run,valid,last,small,unused,inside,spent,by exact_mod_cast bound,work⟩

end ModularGame.Few
