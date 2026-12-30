import ModularGame.Branches

/-!
# The finite batch guarantee with few distinct values

The logarithmic losses, cap, and usage of reserve indices are all
explicit. The probability concerns the actual random reflection
chain followed by the existence of the short-path or direct plan.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Mixing Flow.Split

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {D V : Finset G} {M N : Matching I G} {x : I → G} {S : Finset I}
  {L u w : ℕ}

def Outcome (M Q : Matching I G) (x : I → G) (D : Finset G)
    (S : Finset I) (L u w j : ℕ) :=
  let m := M.holes.card
  let q := scale L u m
  Q.Valid x ∧ Q.used.card = M.used.card + j ∧
  (∀ i ∈ Q.used \ M.used, i ∈ S ∧ x i ∈ D) ∧
  j ≤ cap L m ∧ m ≤ factor w * L * j ∧
  (if D.card ≤ q then (Q.used \ M.used).card ≤ j * copies q D.card * w^10
   else M.used ⊆ Q.used ∧ Set.InjOn x (↑(Q.used \ M.used) : Set I))

theorem Prepared.update (ok : M.Valid x) (valid : N.Valid x) (eq : N.used = M.used)
    (s : Stage (Fintype.card G) L u M.holes.card) (wl : 16 ≤ w)
    (large : L ≤ D.card) (moves : Moves D V L u M.holes.card w)
    (plan : Prepared N x D V S L u M.holes.card w) :
    ∃ Q j, Outcome M Q x D S L u w j := by
  have count : N.holes.card = M.holes.card := by
    rw [valid.card_holes,eq,ok.card_holes]
  have wp : 0 < w := by omega
  have dp := s.lp.trans_le large
  let q := scale L u M.holes.card
  let R := copies q D.card
  let n := Fintype.card G
  have np : 0 < n := Fintype.card_pos
  unfold Prepared at plan
  dsimp only at plan
  by_cases small : D.card ≤ q
  · rw [ite_eq_left small] at plan
    obtain ⟨rp,low,_⟩ := s.room large small
    obtain ⟨Q,j,⟨good,size,mem,cost⟩,le,many⟩ := Append.Prepared.advance plan dp
    rw [eq] at size mem cost
    unfold target at many
    rw [count] at many
    have zp : 0 < Append.denominator n (terminal w) (rate w) := by
      unfold Append.denominator
      positivity
    have gain := s.gain wp (Nat.mul_le_mul_left M.holes.card low)
      (append_denominator wp n) many zp
    refine ⟨Q,j,good,size,mem,le,gain,?_⟩
    rw [ite_eq_left small,mul_assoc]
    exact cost.trans (Nat.mul_le_mul_left _ (gate_cost rp wl))
  · rw [ite_eq_right small] at plan
    have sz := moves.2
    rw [ite_eq_right small] at sz
    obtain ⟨Q,j,⟨⟨good,size,mem,_⟩,sub,inj,_⟩,le,many⟩ := plan
    rw [eq] at size mem sub inj
    rw [count,sz] at many
    have zp : 0 < Direct.denominator n (peak w) (rate w) := by
      unfold Direct.denominator peak
      positivity
    have gain := s.gain wp le_rfl (direct_denominator wp n) many zp
    refine ⟨Q,j,good,size,?_,le,gain,?_⟩
    · exact fun i hi => ⟨(mem _ hi).1,moves.1 (mem _ hi).2⟩
    · rw [ite_eq_right small]
      exact ⟨sub,inj⟩

theorem batch [Nonempty I] (ok : M.Valid x)
    (s : Stage (Fintype.card G) L u M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (large : L ≤ D.card) (reach : u ≤ (Flow.reach D).card)
    (dis : Disjoint M.used S) (room : Reserve x D S L u M.holes.card w) :
    ∃ V, Moves D V L u M.holes.card w ∧
      forecast x (failure x D V S L u M.holes.card w) (steps M.holes.card w) M ≤ 1/2 ∧
      ∀ N, N.Valid x → N.used = M.used → Prepared N x D V S L u M.holes.card w →
        ∃ Q j, Outcome M Q x D S L u w j := by
  obtain ⟨V,moves,tail⟩ := branches ok s big wl large reach dis room
  exact ⟨V,moves,tail,fun _ valid eq plan => plan.update ok valid eq s wl large moves⟩

theorem batch_exists [Nonempty I] (ok : M.Valid x)
    (s : Stage (Fintype.card G) L u M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (large : L ≤ D.card) (reach : u ≤ (Flow.reach D).card)
    (dis : Disjoint M.used S) (room : Reserve x D S L u M.holes.card w) :
    ∃ Q j, Outcome M Q x D S L u w j := by
  obtain ⟨V,_,tail,update⟩ := batch ok s big wl large reach dis room
  by_contra no
  have dom (N : Matching I G) (valid : N.Valid x) (eq : N.used = M.used) :
      1 ≤ failure x D V S L u M.holes.card w N := by
    unfold failure
    split
    next plan => exact (no (update N valid eq plan)).elim
    next => exact le_rfl
  have one := (Append.compare_used (f:=fun _ => 1) ok dom _).trans tail
  rw [Append.forecast_const ok s.mp] at one
  norm_num at one

end ModularGame.Few
