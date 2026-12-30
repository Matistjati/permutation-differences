import ModularGame.Reserve.Early
import ModularGame.Template.Parameters

/-!
# From a reserved matching to the correction procedure

The same interface works for a prefix followed by sampled walks and
for the recursive coset case. In the latter we may replace every
exceptional occurrence and then discard any L labels. A substitution
at a discarded occurrence costs nothing in the resulting matching.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Template Hierarchy

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Q : Matching I G}
  {A V : Finset I} {T : Finset G} {K : AddSubgroup G} {a : G} {L b : ℕ}

theorem coset_setup [Fintype K] (proper : K ≠ ⊤)
    (size : Fintype.card I = Fintype.card G) (small : L ≤ Fintype.card G)
    (lp : 0 < L) (inside : ∀ i ∈ V, x i-a ∈ K) (targets : ∀ g ∈ T, g-a ∈ K)
    (room : Fintype.card G ≤ V.card + T.card*b)
    {call : (K → K) → Equiv.Perm K → Equiv.Perm K → Prop}
    (solve : ∀ y : K → K, ∑ h, y h = 0 →
      ∃ p t : Equiv.Perm K, call y p t ∧ ∀ h, y h = p h + t h) :
    2 * Nat.card K ≤ Fintype.card G ∧
    Nat.card (G ⧸ K) * Nat.card K = Fintype.card G ∧
    ∃ (y : I → G) (C : Finset I) (Q : Matching I G) (z : ℕ),
      Substitution x y (univ \ V) T b ∧ C.card = Fintype.card G-L ∧
      CosetTrace K a y C call Q z ∧ z ≤ 2 * Fintype.card G ∧
      (lifted (univ \ V) Q).Valid (Sum.elim x y) ∧
      (lifted (univ \ V) Q).holes.card = L ∧
      (lifted (univ \ V) Q).used ⊆ univ.disjSum (univ \ V) := by
  have enough : (univ \ V).card ≤ T.card*b := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,size]
    omega
  obtain ⟨y,s⟩ := distribute x enough
  obtain ⟨C,hC,sz⟩ := exists_subset_card_eq
    (show Fintype.card G-L ≤ (univ : Finset I).card by rw [card_univ,size]; omega)
  have incl (i : I) (_ : i ∈ C) : y i-a ∈ K := by
    by_cases h : i ∈ univ \ V
    · exact targets _ (s.chosen i h)
    · rw [s.same i h]
      exact inside _ (by simpa using h)
  obtain ⟨le,eq,Q,z,trace,ok,used,work⟩ :=
    proper_coset proper (show C.card < Fintype.card G by omega) incl solve
  have val := s.lift_valid ok
  obtain ⟨sub,_,cnt⟩ := lift_parts Q (univ \ V) (subset_univ _)
  refine ⟨le,eq,y,C,Q,z,s,sz,trace,work,val,?_,sub⟩
  rw [val.card_holes,cnt,used,sz]
  omega

omit [DecidableEq I] [AddCommGroup G] in
theorem light_sum (x : I → G) (M : ℕ) :
    (light univ x M).card = ∑ g, if freq univ x g ≤ M then freq univ x g else 0 := by
  rw [← freq_sum (light univ x M) x]
  exact sum_congr rfl fun g _ => freq_filtered _ x (fun v => freq univ x v ≤ M) g

def IsProblem (C : Scales (Fintype.card G)) (x : I → G) (T : Finset G) (P : Problem G) :=
  P.toScales = C ∧ P.g = freq univ x ∧ P.Y = T

omit [DecidableEq I] [AddCommGroup G] in
theorem problem (C : Scales (Fintype.card G))
    (size : Fintype.card I = Fintype.card G)
    (many : Fintype.card G ≤ 4*(light univ x C.M).card)
    (few : 64*T.card ≤ C.L) (high : ∀ g ∈ T, C.F ≤ freq univ x g) :
    ∃ P, IsProblem C x T P := by
  have total : ∑ g, freq univ x g = Fintype.card G := by
    rw [freq_sum,card_univ,size]
  rw [light_sum] at many
  exact ⟨⟨C,freq univ x,T,total,many,few,high⟩,rfl,rfl,rfl⟩

omit [DecidableEq I] in
theorem Substitution.correction {N : Matching (I ⊕ I) G}
    {C : Scales (Fintype.card G)} {P : Problem G}
    (s : Substitution x y A T b) (p : IsProblem C x T P)
    (bound : b*C.L^2 ≤ C.F*C.Z)
    (ok : N.Valid (Sum.elim x y)) (sub : N.used ⊆ univ.disjSum A)
    (low : C.L ≤ N.holes.card) (high : N.holes.card ≤ 2*C.L) :
    ∃ M, Represents N (Sum.elim x y) M ∧ Within P M := by
  obtain ⟨M,rep⟩ := represent ok
  have holes : M.holes = N.holes.card := by rw [State.holes,rep.size,ok.card_holes]
  obtain ⟨rfl,counts,targets⟩ := p
  refine ⟨M,rep,Within.start (by rwa [holes]) (by rwa [holes]) ?_ ?_⟩
  · intro g hg
    rw [State.gap,rep.count,counts]
    exact Nat.sub_eq_zero_of_le ((s.excess sub g).2 (targets ▸ hg))
  · intro g
    rw [State.gap,rep.count,counts]
    have h := (s.excess sub g).1
    exact (Nat.mul_le_mul_right _ (show freq N.used (Sum.elim x y) g - freq univ x g ≤ b
      by omega)).trans bound

end ModularGame.Reserve
