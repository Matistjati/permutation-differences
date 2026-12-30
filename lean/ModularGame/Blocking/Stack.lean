import ModularGame.Shortening

/-!
# Loop erasure and its charge

Process a walk from the end. On a repeated vertex, pop the intervening
vertices and retain the suffix beginning at that vertex. Each input
vertex is inspected once and each discarded stack entry is popped once.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {T : Finset G} {σ : Equiv.Perm G}

inductive Pop : Journey T σ → G → Journey T σ → ℕ → Prop
  | here (w : Journey T σ) : Pop w w.start w 0
  | next {w z : Journey T σ} {q a : G} {t : ℕ} (allowed : a ∈ T)
      (ne : σ (w.start-a) ≠ q) (tail : Pop w q z t) :
      Pop (.step allowed w) q z (t+1)

theorem pop {w : Journey T σ} {q : G} (used : 0 < w.visits q) : ∃ z t, Pop w q z t := by
  induction w with
  | stop v =>
    have eq : v=q := by
      by_contra ne
      simp [Journey.visits,delta,ne] at used
    exact eq ▸ ⟨_,_,.here (.stop v)⟩
  | @step a ha w ih =>
    by_cases hit : σ (w.start-a) = q
    · subst q
      exact ⟨_,_,.here (.step ha w)⟩
    rw [Journey.visits,delta,ite_eq_right hit,zero_add] at used
    obtain ⟨z,t,h⟩ := ih used
    exact ⟨_,_,.next ha hit h⟩

theorem Pop.bound {w z : Journey T σ} {q : G} {t : ℕ} (h : Pop w q z t) :
    z.start = q ∧ z.finish = w.finish ∧ z.length+t = w.length ∧
      ∀ v, z.visits v ≤ w.visits v := by
  induction h with
  | here => exact ⟨rfl,rfl,rfl,fun _ => le_rfl⟩
  | next _ _ _ ih =>
    exact ⟨ih.1,ih.2.1,by rw [Journey.length,← ih.2.2.1,add_assoc],
      fun v => (ih.2.2.2 v).trans (Nat.le_add_left _ _)⟩

inductive Stack : Journey T σ → Journey T σ → ℕ → Prop
  | stop (q : G) : Stack (.stop q) (.stop q) 1
  | push {w z : Journey T σ} {a : G} {t : ℕ} (allowed : a ∈ T) (tail : Stack w z t)
      (fresh : z.visits (σ (z.start-a)) = 0) :
      Stack (.step allowed w) (.step allowed z) (t+1)
  | loop {w z y : Journey T σ} {a : G} {t b : ℕ} (allowed : a ∈ T) (tail : Stack w z t)
      (back : Pop z (σ (z.start-a)) y b) :
      Stack (.step allowed w) y (t+b+1)

theorem stack (w : Journey T σ) : ∃ z t, Stack w z t := by
  induction w with
  | stop => exact ⟨_,_,.stop _⟩
  | @step a ha w ih =>
    obtain ⟨z,t,h⟩ := ih
    rcases Nat.eq_zero_or_pos (z.visits (σ (z.start-a))) with fresh|hit
    · exact ⟨_,_,.push ha h fresh⟩
    obtain ⟨y,b,back⟩ := pop hit
    exact ⟨_,_,.loop ha h back⟩

theorem Stack.bound {w z : Journey T σ} {t : ℕ} (h : Stack w z t) :
    z.start=w.start ∧ z.finish=w.finish ∧ z.length+t ≤ 2*w.length ∧
      (∀ q, z.visits q ≤ w.visits q) ∧ ∀ q, z.visits q ≤ 1 := by
  induction h with
  | stop v =>
    refine ⟨rfl,rfl,by simp [Journey.length],fun _ => le_rfl,?_⟩
    intro q
    simp [Journey.visits,delta]
    split <;> omega
  | @push w z a t _ _ fresh ih =>
    obtain ⟨fst,lst,price,vis,once⟩ := ih
    refine ⟨by simp only [Journey.start,fst],lst,by rw [Journey.length,Journey.length]; omega,?_,?_⟩
    · intro q
      rw [Journey.visits,Journey.visits,fst]
      exact Nat.add_le_add_left (vis q) _
    intro q
    rw [Journey.visits,delta]
    split
    · subst q
      omega
    simpa using once q
  | loop _ _ back ih =>
    obtain ⟨fst,lst,price,vis,once⟩ := ih
    obtain ⟨first,last,bill,fewer⟩ := back.bound
    refine ⟨by simp only [Journey.start,first,fst],last.trans lst,by rw [Journey.length]; omega,
      fun q => (fewer q).trans ((vis q).trans (Nat.le_add_left _ _)),
      fun q => (fewer q).trans (once q)⟩

inductive Stacks : Multiset (Journey T σ) → Multiset (Journey T σ) → ℕ → Prop
  | nil : Stacks 0 0 0
  | cons {w z : Journey T σ} {P Q : Multiset (Journey T σ)} {t b : ℕ}
      (head : Stack w z t) (tail : Stacks P Q b) :
      Stacks (w ::ₘ P) (z ::ₘ Q) (t+b)

theorem erase_all (P : Multiset (Journey T σ)) : ∃ Q b, Stacks P Q b := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨_,_,.nil⟩
  | cons w P ih =>
    obtain ⟨Q,b,tail⟩ := ih
    obtain ⟨z,t,head⟩ := stack w
    exact ⟨_,_,.cons head tail⟩

theorem Stacks.bound {P Q : Multiset (Journey T σ)} {b : ℕ} (h : Stacks P Q b) :
    (∀ v, starts Q v=starts P v) ∧ (∀ v, ends Q v=ends P v) ∧
      cost Q+b ≤ 2*cost P ∧ (∀ v, visits Q v ≤ visits P v) ∧
      ∀ w ∈ Q, ∀ v, w.visits v ≤ 1 := by
  induction h with
  | nil => simp [cost]
  | cons head _ ih =>
    obtain ⟨first,last,bill,fewer,one⟩ := head.bound
    obtain ⟨fst,lst,price,vis,once⟩ := ih
    refine ⟨by simp only [starts_cons,first,fst,implies_true],by simp only
      [ends_cons,last,lst,implies_true],by rw [cost_cons,cost_cons]; omega,?_,?_⟩
    · intro v
      rw [visits_cons,visits_cons]
      exact Nat.add_le_add (fewer v) (vis v)
    intro w hw
    rcases Multiset.mem_cons.mp hw with rfl|hw
    · exact one
    exact once _ hw

end ModularGame.Blocking
