import ModularGame.Balance

/-!
# Decomposing an integral split-network flow into walks

A journey records a last destination and the successive allowed
labels leading to it. Its start is recovered by applying the inverse
of each permitted transition. The decomposition accounts for every
unit of supply and never exceeds the given gate or exit flows.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {G : Type*}

inductive Journey (T : Finset G) (σ : Equiv.Perm G)
  | stop (v : G) : Journey T σ
  | step {a : G} (allowed : a ∈ T) (rest : Journey T σ) : Journey T σ

variable {T : Finset G} {σ : Equiv.Perm G}

def Journey.finish : Journey T σ → G
  | .stop v => v
  | .step _ w => w.finish

def Journey.length : Journey T σ → ℕ
  | .stop _ => 1
  | .step _ w => w.length + 1

variable [AddCommGroup G]

def Journey.start : Journey T σ → G
  | .stop v => v
  | .step (a:=a) _ w => σ (w.start - a)

variable [DecidableEq G]

def Journey.visits (q : G) : Journey T σ → ℕ
  | .stop v => delta v q
  | .step (a:=a) _ w => delta (σ (w.start-a)) q + w.visits q

def starts (P : Multiset (Journey T σ)) (q : G) :=
  (P.map (fun w => delta w.start q)).sum

def ends (P : Multiset (Journey T σ)) (q : G) :=
  (P.map (fun w => delta w.finish q)).sum

def visits (P : Multiset (Journey T σ)) (q : G) :=
  (P.map (fun w => w.visits q)).sum

def cost (P : Multiset (Journey T σ)) := (P.map Journey.length).sum

variable {w : Journey T σ} {P : Multiset (Journey T σ)} {q : G}

@[simp] theorem starts_cons (w : Journey T σ) (P : Multiset (Journey T σ)) (q : G) :
    starts (w ::ₘ P) q = delta w.start q + starts P q := by simp [starts]

omit [AddCommGroup G] in
@[simp] theorem ends_cons (w : Journey T σ) (P : Multiset (Journey T σ)) (q : G) :
    ends (w ::ₘ P) q = delta w.finish q + ends P q := by simp [ends]

@[simp] theorem visits_cons (w : Journey T σ) (P : Multiset (Journey T σ)) (q : G) :
    visits (w ::ₘ P) q = w.visits q + visits P q := by simp [visits]

omit [AddCommGroup G] [DecidableEq G] in
@[simp] theorem cost_cons (w : Journey T σ) (P : Multiset (Journey T σ)) :
    cost (w ::ₘ P) = w.length + cost P := by simp [cost]

theorem starts_pos (pos : 0 < starts P q) : ∃ w ∈ P, w.start = q := by
  induction P using Multiset.induction_on with
  | empty => simp [starts] at pos
  | cons w P ih =>
    by_cases h : w.start = q
    · exact ⟨w,Multiset.mem_cons_self _ _,h⟩
    · rw [starts_cons,delta,ite_eq_right h,zero_add] at pos
      obtain ⟨v,hv,eq⟩ := ih pos
      exact ⟨v,Multiset.mem_cons_of_mem hv,eq⟩

theorem visits_pos (pos : 0 < visits P q) : ∃ w ∈ P, 0 < w.visits q := by
  induction P using Multiset.induction_on with
  | empty => simp [visits] at pos
  | cons w P ih =>
    by_cases h : 0 < w.visits q
    · exact ⟨w,Multiset.mem_cons_self _ _,h⟩
    · rw [visits_cons] at pos
      obtain ⟨v,hv,eq⟩ := ih (by omega)
      exact ⟨v,Multiset.mem_cons_of_mem hv,eq⟩

variable [Fintype G]

theorem start_sum (P : Multiset (Journey T σ)) : ∑ q, starts P q = P.card := by
  induction P using Multiset.induction_on with
  | empty => simp [starts]
  | cons w P ih => simp [sum_add_distrib,delta,ih,add_comm]

omit [AddCommGroup G] in
theorem end_sum (P : Multiset (Journey T σ)) : ∑ q, ends P q = P.card := by
  induction P using Multiset.induction_on with
  | empty => simp [ends]
  | cons w P ih => simp [sum_add_distrib,delta,ih,add_comm]

theorem Journey.visit_sum (w : Journey T σ) : ∑ q, w.visits q = w.length := by
  induction w with
  | stop => simp [Journey.visits,delta,Journey.length]
  | step _ _ ih => simp [Journey.visits,delta,Journey.length,sum_add_distrib,ih,add_comm]

theorem visit_sum (P : Multiset (Journey T σ)) : ∑ q, visits P q = cost P := by
  induction P using Multiset.induction_on with
  | empty => simp [visits,cost]
  | cons w P ih => simp [sum_add_distrib,Journey.visit_sum,ih]

variable {s g b : G → ℕ} {u : G × G → ℕ}

theorem Balance.decompose {s g b : G → ℕ} {u : G × G → ℕ} (ok : Balance σ T s g b u) :
    ∃ P : Multiset (Journey T σ), (∀ v, starts P v = s v) ∧
      (∀ v, ends P v ≤ b v) ∧ ∀ v, visits P v ≤ g v := by
  by_cases some : ∃ q, 0 < s q
  · obtain ⟨q,pos⟩ := some
    have gp := ok.gate_pos pos
    by_cases out : 0 < b q
    · obtain ⟨P,first,last,count⟩ := (ok.finish pos out).decompose
      refine ⟨Journey.stop q ::ₘ P,?_,?_,?_⟩
      · intro v
        rw [starts_cons,Journey.start,first,add_comm,dec_eq pos]
      · intro v
        rw [ends_cons,Journey.finish,add_comm]
        exact (Nat.add_le_add_right (last v) _).trans (dec_eq out v).le
      · intro v
        rw [visits_cons,Journey.visits,add_comm]
        exact (Nat.add_le_add_right (count v) _).trans (dec_eq gp v).le
    · obtain ⟨a,edge⟩ := ok.next pos out
      obtain ⟨P,first,last,count⟩ := (ok.advance pos edge).decompose
      let v := σ.symm q + a
      have positive : 0 < starts P v := by rw [first]; simp [v,delta]
      obtain ⟨w,hw,eq⟩ := starts_pos positive
      obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hw
      have e : σ (w.start-a) = q := by rw [eq]; simp [v]
      refine ⟨Journey.step (ok.allowed _ edge) w ::ₘ Q,?_,?_,?_⟩
      · intro y
        have h := first y
        rw [starts_cons,eq] at h
        rw [starts_cons,Journey.start,e]
        have d := dec_eq pos y
        unfold v at h
        omega
      · intro y
        rw [ends_cons,Journey.finish]
        simpa using last y
      · intro y
        have h := count y
        rw [visits_cons] at h
        rw [visits_cons,Journey.visits,e]
        have d := dec_eq gp y
        omega
  · push Not at some
    refine ⟨0,fun v => ?_,fun v => ?_,fun v => ?_⟩
    · simp [starts,Nat.eq_zero_of_le_zero (some v)]
    · simp [ends]
    · simp [visits]
termination_by ∑ v, g v
decreasing_by all_goals exact Nat.lt_of_succ_le (dec_sum gp).le

end ModularGame.Flow.Split
