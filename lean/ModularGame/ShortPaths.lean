import ModularGame.Shortening

/-!
# Many short, simple paths

At least three quarters of the flow units can be retained as simple
paths with at most 4C destination visits. They obey the gate, supply
and terminal caps. A sum of squared visit counts controls conflicts.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {G : Type*} {T : Finset G} {σ : Equiv.Perm G}
  {P : Multiset (Journey T σ)} {R B C : ℕ}

def kept (P : Multiset (Journey T σ)) (C : ℕ) :=
  P.filter (fun w => w.length ≤ 4*C)

theorem kept_count (P : Multiset (Journey T σ)) (C : ℕ) :
    (kept P C).card ≤ P.card ∧ 4*C*P.card ≤ 4*C*(kept P C).card + cost P := by
  induction P using Multiset.induction_on with
  | empty => simp [kept,cost]
  | cons w P ih =>
    rw [Multiset.card_cons,cost_cons]
    by_cases small : w.length ≤ 4*C
    · have eq : kept (w ::ₘ P) C = w ::ₘ kept P C :=
        Multiset.filter_cons_of_pos _ small
      rw [eq, Multiset.card_cons,mul_add,mul_add,mul_one]
      omega
    · have eq : kept (w ::ₘ P) C = kept P C := Multiset.filter_cons_of_neg _ small
      rw [eq,mul_add,mul_one]
      omega

theorem kept_le (P : Multiset (Journey T σ)) (C : ℕ) (f : Journey T σ → ℕ) :
    ((kept P C).map f).sum ≤ (P.map f).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [kept]
  | cons w P ih =>
    by_cases small : w.length ≤ 4*C
    · have eq : kept (w ::ₘ P) C = w ::ₘ kept P C :=
        Multiset.filter_cons_of_pos _ small
      rw [eq]
      simpa using ih
    · have eq : kept (w ::ₘ P) C = kept P C := Multiset.filter_cons_of_neg _ small
      rw [eq,Multiset.map_cons,Multiset.sum_cons]
      exact ih.trans (Nat.le_add_left _ _)

variable [AddCommGroup G] [DecidableEq G] [Fintype G]
  {D H : Finset G} {s : G → ℕ}

theorem Routes.many (run : Routes s B C P) (minimal : Minimal s B C P)
    (bp : 0 < B) (cp : 0 < C) :
    3 * P.card ≤ 4 * (kept P C).card := by
  apply Nat.le_of_mul_le_mul_left _ cp
  linarith [(kept_count P C).2,run.cost_le minimal bp]

theorem Routes.squared (run : Routes s B C P) (minimal : Minimal s B C P)
    (bp : 0 < B) : ∑ q, (visits P q)^2 ≤ P.card * C^2 := by
  calc
    _ ≤ ∑ q, C * visits P q := by
      apply sum_le_sum
      intro q _
      rw [sq]
      exact Nat.mul_le_mul_right _ (run.count q)
    _ = C * cost P := by rw [← mul_sum,visit_sum]
    _ ≤ C * (C * P.card) := Nat.mul_le_mul_left _ (run.cost_le minimal bp)
    _ = _ := by ring

/-- A family with multiplicity, since several flow units can take
the same path. The supply is indexed by first destination. -/
structure Short (H D T : Finset G) (R B C : ℕ) (σ : Equiv.Perm G)
    (P : Multiset (Journey T σ)) : Prop where
  many : 3 * target H D R ≤ 4 * P.card
  size : P.card ≤ target H D R
  short : ∀ w ∈ P, w.length ≤ 4*C
  simple : ∀ w ∈ P, ∀ q, w.visits q ≤ 1
  first : ∀ v, starts P v ≤ supplyAt H D R v
  last : ∀ v, ends P v ≤ B
  count : ∀ v, visits P v ≤ C
  squared : ∑ v, (visits P v)^2 ≤ target H D R * C^2

theorem Full.short (full : Full H D T R B C σ) (bp : 0 < B) (cp : 0 < C) :
    ∃ P, Short H D T R B C σ P := by
  obtain ⟨f,feasible,_⟩ := full
  obtain ⟨P,first,last,count⟩ := (balance_of_circulation feasible).decompose
  have decomposed : Routes (fun q => f (feed q)) B C P :=
    ⟨first,fun q => (last q).trans (feasible.bounded (drain q)),
      fun q => (count q).trans (feasible.bounded (gate q))⟩
  obtain ⟨Q,run,minimal⟩ := decomposed.minimize
  have size : Q.card = target H D R := by
    rw [← start_sum,sum_congr rfl (fun q _ => run.first q),feed_sum feasible]
  refine ⟨kept Q C,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← size]; exact run.many minimal bp cp
  · exact (kept_count Q C).1.trans size.le
  · exact fun _ hw => (Multiset.mem_filter.mp hw).2
  · exact fun w hw => run.simple minimal w (Multiset.mem_filter.mp hw).1
  · intro v
    exact (kept_le Q C (fun w => delta w.start v)).trans
      ((run.first v).le.trans (feasible.bounded (feed v)))
  · intro v
    exact (kept_le Q C (fun w => delta w.finish v)).trans (run.last v)
  · intro v
    exact (kept_le Q C (fun w => w.visits v)).trans (run.count v)
  · rw [← size]
    apply le_trans _ (run.squared minimal bp)
    exact sum_le_sum fun v _ => Nat.pow_le_pow_left (kept_le Q C (fun w => w.visits v)) _

open scoped Classical in
def noShort (H D T : Finset G) (R B C : ℕ) : ℝ :=
  if ∃ σ, ¬ ∃ P, Short H D T R B C σ P then 1 else 0

theorem noShort_le (H D T : Finset G) (bp : 0 < B) (cp : 0 < C) (R : ℕ) :
    noShort H D T R B C ≤ noFlow H D T R B C := by
  unfold noShort noFlow
  split
  next bad =>
    obtain ⟨σ,fail⟩ := bad
    have e : ∃ σ, ¬ Full H D T R B C σ := ⟨σ,fun h => fail (h.short bp cp)⟩
    rw [ite_eq_left e]
  next => split <;> norm_num

variable {I : Type*} {j Q : ℕ} {a : G} {L : ℝ}

theorem short_tail (ha : a ∈ D) (big : Fintype.card G < 2^j)
    (lo : D.card ≤ Q) (hi : Q ≤ (reach D).card)
    (ratio : (R:ℝ)*D.card ≤ 2*(Q:ℝ)) (lp : (3*(4*j+1):ℕ) ≤ L)
    (exit : 2*L ≤ B) (through : B + 4*(R:ℝ)*(2*L)^3 ≤ C) :
    ∃ T ⊆ D, a ∈ T ∧ T.card ≤ 4*j+1 ∧
      ∀ (x : I → G) (M : Matching I G), M.Valid x → 0 < M.holes.card → ∀ steps,
        Mixing.forecast x (fun N => noShort N.holes D T R B C) steps M ≤
          ((j:ℝ)+1) * Fintype.card G *
            errorRate (Fintype.card G) M.holes.card steps Q L := by
  obtain ⟨T,sub,mem,sz,prob⟩ := integral_tail (I:=I) ha big lo hi ratio lp exit through
  have pos : 0 < L := lt_of_lt_of_le (by positivity) lp
  have bp : 0 < B := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) exit)
  have cp : 0 < C := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) through)
  refine ⟨T,sub,mem,sz,?_⟩
  intro x M ok alive steps
  apply le_trans _ (prob x M ok alive steps)
  exact Mixing.forecast_mono x (fun N => noShort_le N.holes D T bp cp R) M steps

end ModularGame.Flow.Split
