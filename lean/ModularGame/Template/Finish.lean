import ModularGame.Template.Cost

/-!
# Completion and the template-correction theorem

Every terminal outcome of the retry algorithm is labelled by
a correct completion in the prescribed order. The argument works
after an arbitrary relabelling of a partial assignment.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [Fintype I] [DecidableEq I] {P : Problem G} {M : State G}
  {l : Law (State G)} {x : I → G}

theorem close (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i=0)
    (counts : P.g = freq univ x) (ok : Within P M) (small : finished P M) :
    ∃ a b c, Finish M P.L x a b c ∧ c ≤ P.finish := by
  obtain ⟨U,sub,card,cap⟩ := M.trim P.g
  have v := M.valid U
  have eq : (index U).holes.card = Fintype.card G-U.card := v.card_holes
  have low := ok.low
  have high := ok.high
  have le := card_le_card sub
  have lp := P.positive
  unfold State.holes at low high
  have pos : 0 < (index U).holes.card := by omega
  have good (d : G) : freq U M.label d ≤ freq univ x d := by
    have := cap d
    rwa [counts] at this
  obtain ⟨a,b,c,complete,price⟩ := Retire.complete size zero v pos good
  rw [eq] at price
  unfold finished at small
  exact ⟨a,b,c,⟨U,sub,by unfold State.holes; omega,complete,price⟩,
    price.trans (Nat.mul_le_mul_right _ (by omega))⟩

structure Correction (P : Problem G) (M : State G) (x : I → G)
    (l : Law (State G)) : Prop where
  run : BlockRun P M l
  account : Accounting P l
  terminal : ∀ N, l.reaches N → finished P N → ∃ a b c, Finish N P.L x a b c ∧ c ≤ P.finish

theorem Correction.result (q : Correction P M x l) : ∃ a b : I ≃ G, ∀ i, x i = a i + b i := by
  obtain ⟨N,h,stop⟩ := Law.hits ((by norm_num : (0:ℝ) < 1/2).trans_le q.account.chance)
  obtain ⟨a,b,c,finish,_⟩ := q.terminal N h stop
  exact ⟨a,b,finish.result⟩

theorem correct (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i=0)
    (counts : P.g = freq univ x) (ok : Within P M) : ∃ l, Correction P M x l := by
  obtain ⟨l,run⟩ := rounds ok P.rounds
  exact ⟨l,run,accounting ok run,
    fun N h => close size zero counts ((run.average ok).valid N h)⟩

theorem from_matching {J : Type*} {y : J → G} {Q : Matching J G}
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i=0)
    (counts : P.g = freq univ x) (valid : Q.Valid y)
    (low : P.L ≤ Q.holes.card) (high : Q.holes.card ≤ 2*P.L)
    (outside : ∀ d ∉ P.Y, freq Q.used y d ≤ P.g d)
    (limit : ∀ d, (freq Q.used y d-P.g d)*P.L^2 ≤ P.F*P.Z) :
    ∃ M l, Represents Q y M ∧ Correction P M x l := by
  obtain ⟨M,rep⟩ := represent valid
  have holes : M.holes = Q.holes.card := by rw [State.holes,rep.size,valid.card_holes]
  have ok : Within P M := by
    apply Within.start (by rwa [holes]) (by rwa [holes])
    · intro d hd
      rw [State.gap,rep.count]
      exact Nat.sub_eq_zero_of_le (outside d hd)
    intro d
    rw [State.gap,rep.count]
    exact limit d
  obtain ⟨l,h⟩ := correct size zero counts ok
  exact ⟨M,l,rep,h⟩

end ModularGame.Template
