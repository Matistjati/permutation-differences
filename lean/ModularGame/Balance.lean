import ModularGame.SplitNetwork

/-!
# Local conservation and one-unit updates

To decompose an integral flow, take one unit of supply at q and
either send it to the sink or continue through a positive transition.
In the second case the next destination receives one extra unit of
supply. In both cases the sum of remaining gate flows decreases.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {α G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {σ : Equiv.Perm G} {D T H : Finset G} {R B C : ℕ} {f : Arc G → ℕ}

def toVertex (σ : Equiv.Perm G) (e : G × G) := σ.symm e.1 + e.2

def sumAt [Fintype α] (g : α → G) (u : α → ℕ) (q : G) :=
  ∑ e, if g e = q then u e else 0

structure Balance (σ : Equiv.Perm G) (T : Finset G)
    (s g b : G → ℕ) (u : G × G → ℕ) : Prop where
  enter : ∀ q, s q + sumAt (toVertex σ) u q = g q
  leave : ∀ q, b q + sumAt Prod.fst u q = g q
  allowed : ∀ e, 0 < u e → e.2 ∈ T

theorem balance_of_circulation (ok : (network H D T R B C σ).Circulation f) :
    Balance σ T (fun q => f (feed q)) (fun q => f (gate q)) (fun q => f (drain q))
      (fun e => f (link e.1 e.2)) := by
  constructor
  · intro q
    have e := ok.conserved (minus q)
    simpa [network,head,tail,Fintype.sum_sum_type,source,sink,minus,plus,
      feed,gate,link,sumAt,toVertex] using e
  · intro q
    have e := ok.conserved (plus q)
    symm
    simpa [network,head,tail,Fintype.sum_sum_type,source,sink,minus,plus,
      gate,drain,link,sumAt] using e
  · intro e pos
    have edge : 0 < capacity H D T R B C (link e.1 e.2) := pos.trans_le (ok.bounded _)
    by_contra no
    simp [capacity,link,no] at edge

theorem feed_sum (ok : (network H D T R B C σ).Circulation f) :
    (∑ q, f (feed q)) = target H D R := by
  have e := ok.conserved source
  have size : f back = target H D R := ok.forced back rfl
  rw [← size]
  symm
  simpa [network,head,tail,Fintype.sum_sum_type,source,sink,minus,plus,feed,back] using e

def delta [DecidableEq α] (a v : α) : ℕ := if a = v then 1 else 0

def dec [DecidableEq α] (u : α → ℕ) (a v : α) := u v - delta a v

theorem dec_eq [DecidableEq α] {u : α → ℕ} {a : α} (pos : 0 < u a) (v : α) :
    dec u a v + delta a v = u v := by
  unfold dec delta
  by_cases e : a=v
  · subst v; simp; omega
  · simp [e]

omit [AddCommGroup G] in
theorem dec_sum {u : G → ℕ} {a : G} (pos : 0 < u a) :
    (∑ v, dec u a v) + 1 = ∑ v, u v := by
  have e : ∑ v, delta a v = 1 := by simp [delta]
  rw [← e,← sum_add_distrib]
  exact sum_congr rfl fun v _ => dec_eq pos v

omit [AddCommGroup G] [Fintype G] in
theorem sumAt_dec [DecidableEq α] [Fintype α] (g : α → G) {u : α → ℕ} {a : α}
    (pos : 0 < u a) (q : G) :
    sumAt g (dec u a) q + delta (g a) q = sumAt g u q := by
  have e : ∑ v, (if a = v then delta (g v) q else 0) = delta (g a) q := by simp
  rw [sumAt,sumAt,← e,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases eq : a = v
  · subst v
    by_cases h : g a = q
    · simpa only [ite_true,h,delta] using dec_eq pos a
    · simp [h,delta]
  · simp [dec,delta,eq]

variable {s g b : G → ℕ} {u : G × G → ℕ} {q : G}

theorem Balance.gate_pos (ok : Balance σ T s g b u) (pos : 0 < s q) : 0 < g q := by
  rw [← ok.enter]
  omega

theorem Balance.finish (ok : Balance σ T s g b u) (pos : 0 < s q) (out : 0 < b q) :
    Balance σ T (dec s q) (dec g q) (dec b q) u := by
  refine ⟨?_,?_,ok.allowed⟩
  · intro v
    have h := dec_eq (ok.gate_pos pos) v
    have e := dec_eq pos v
    have a := ok.enter v
    omega
  · intro v
    have h := dec_eq (ok.gate_pos pos) v
    have e := dec_eq out v
    have a := ok.leave v
    omega

theorem Balance.next (ok : Balance σ T s g b u) (pos : 0 < s q) (out : ¬ 0 < b q) :
    ∃ a : G, 0 < u (q,a) := by
  have e := ok.leave q
  have p := ok.gate_pos pos
  have hit : sumAt Prod.fst u q ≠ 0 := by omega
  obtain ⟨⟨v,a⟩,_,edge⟩ := exists_ne_zero_of_sum_ne_zero hit
  by_cases h : v = q
  · subst v; exact ⟨a,Nat.pos_of_ne_zero (by simpa using edge)⟩
  · simp [h] at edge

theorem Balance.advance (ok : Balance σ T s g b u) (pos : 0 < s q)
    {a : G} (edge : 0 < u (q,a)) :
    Balance σ T (fun v => dec s q v + delta (σ.symm q+a) v) (dec g q) b (dec u (q,a)) := by
  constructor
  · intro v
    have h := dec_eq (ok.gate_pos pos) v
    have e := dec_eq pos v
    have a' := ok.enter v
    have d := sumAt_dec (toVertex σ) edge v
    change sumAt (toVertex σ) (dec u (q,a)) v + delta (σ.symm q+a) v =
      sumAt (toVertex σ) u v at d
    omega
  · intro v
    have h := dec_eq (ok.gate_pos pos) v
    have a' := ok.leave v
    have d := sumAt_dec Prod.fst edge v
    change sumAt Prod.fst (dec u (q,a)) v + delta q v = sumAt Prod.fst u v at d
    omega
  · intro e positive
    exact ok.allowed e (positive.trans_le (Nat.sub_le _ _))

end ModularGame.Flow.Split
