import ModularGame.Journeys

/-!
# Simple paths and the gate visit count

Minimize total length among decompositions with the prescribed
starts and the given gate and terminal caps. A repeated vertex
permits loop erasure. A used vertex without any path ending there
permits truncation. Both would yield a shorter decomposition.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {T : Finset G} {σ : Equiv.Perm G} {q : G} {w : Journey T σ}

omit [AddCommGroup G] [DecidableEq G] in
theorem Journey.positive (w : Journey T σ) : 0 < w.length := by
  cases w <;> simp [Journey.length]

theorem Journey.drop (pos : 0 < w.visits q) :
    ∃ z : Journey T σ, z.start = q ∧ z.finish = w.finish ∧
      z.length ≤ w.length ∧ ∀ v, z.visits v ≤ w.visits v := by
  induction w with
  | stop v =>
    have e : v = q := by
      by_contra no
      simp [visits,delta,no] at pos
    exact ⟨.stop v,e,rfl,le_rfl,fun _ => le_rfl⟩
  | @step a ha w ih =>
    by_cases hit : σ (w.start-a) = q
    · exact ⟨.step ha w,hit,rfl,le_rfl,fun _ => le_rfl⟩
    · rw [visits,delta,ite_eq_right hit,zero_add] at pos
      obtain ⟨z,first,last,len,bound⟩ := ih pos
      exact ⟨z,first,last,len.trans (Nat.le_succ _),
        fun v => (bound v).trans (Nat.le_add_left _ _)⟩

theorem Journey.truncate (pos : 0 < w.visits q) (ne : w.finish ≠ q) :
    ∃ z : Journey T σ, z.start = w.start ∧ z.finish = q ∧
      z.length < w.length ∧ ∀ v, z.visits v ≤ w.visits v := by
  induction w with
  | stop v =>
    change v ≠ q at ne
    simp [visits,delta,ne] at pos
  | @step a ha w ih =>
    by_cases hit : σ (w.start-a) = q
    · refine ⟨.stop q,hit.symm,rfl,?_,?_⟩
      · rw [length,length]; exact Nat.succ_lt_succ w.positive
      · intro v
        rw [visits,visits,hit]
        exact Nat.le_add_right _ _
    · rw [visits,delta,ite_eq_right hit,zero_add] at pos
      obtain ⟨z,first,last,len,bound⟩ := ih pos ne
      refine ⟨.step ha z,?_,last,Nat.succ_lt_succ len,?_⟩
      · simp only [start,first]
      · intro v
        rw [visits,visits,first]
        exact Nat.add_le_add_left (bound v) _

theorem Journey.erase_loop (repeatHit : 1 < w.visits q) :
    ∃ z : Journey T σ, z.start = w.start ∧ z.finish = w.finish ∧
      z.length < w.length ∧ ∀ v, z.visits v ≤ w.visits v := by
  induction w with
  | stop v =>
    unfold visits delta at repeatHit
    split at repeatHit <;> omega
  | @step a ha w ih =>
    by_cases hit : σ (w.start-a) = q
    · rw [visits,delta,ite_eq_left hit] at repeatHit
      obtain ⟨z,first,last,len,bound⟩ := drop (show 0 < w.visits q by omega)
      exact ⟨z,first.trans hit.symm,last,Nat.lt_succ_iff.mpr len,
        fun v => (bound v).trans (Nat.le_add_left _ _)⟩
    · rw [visits,delta,ite_eq_right hit,zero_add] at repeatHit
      obtain ⟨z,first,last,len,bound⟩ := ih repeatHit
      refine ⟨.step ha z,?_,last,Nat.succ_lt_succ len,?_⟩
      · simp only [start,first]
      · intro v
        rw [visits,visits,first]
        exact Nat.add_le_add_left (bound v) _

structure Routes (s : G → ℕ) (B C : ℕ) (P : Multiset (Journey T σ)) : Prop where
  first : ∀ q, starts P q = s q
  last : ∀ q, ends P q ≤ B
  count : ∀ q, visits P q ≤ C

variable {s : G → ℕ} {B C : ℕ} {P : Multiset (Journey T σ)}

def Minimal (s : G → ℕ) (B C : ℕ) (P : Multiset (Journey T σ)) :=
  ∀ Q : Multiset (Journey T σ), Routes s B C Q → cost P ≤ cost Q

theorem Routes.minimize (run : Routes s B C P) :
    ∃ Q : Multiset (Journey T σ), Routes s B C Q ∧ Minimal s B C Q := by
  classical
  have some : ∃ n : ℕ, ∃ Q : Multiset (Journey T σ), Routes s B C Q ∧ cost Q = n :=
    ⟨cost P,P,run,rfl⟩
  obtain ⟨Q,hQ,e⟩ := Nat.find_spec some
  exact ⟨Q,hQ,fun W hW => e.le.trans (Nat.find_min' some ⟨W,hW,rfl⟩)⟩

theorem Routes.simple (run : Routes s B C P) (minimal : Minimal s B C P)
    (w : Journey T σ) (hw : w ∈ P) (q : G) : w.visits q ≤ 1 := by
  by_contra! twice
  obtain ⟨z,start,last,short,le⟩ := w.erase_loop twice
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hw
  have other : Routes s B C (z ::ₘ Q) := by
    constructor
    · intro v
      rw [starts_cons,start,← starts_cons]
      exact run.first _
    · intro v
      rw [ends_cons,last,← ends_cons]
      exact run.last _
    · intro v
      rw [visits_cons]
      exact (Nat.add_le_add_right (le v) _).trans (by rw [← visits_cons]; exact run.count _)
  have bound := minimal _ other
  rw [cost_cons,cost_cons] at bound
  omega

theorem Routes.host (run : Routes s B C P) (minimal : Minimal s B C P)
    (bp : 0 < B) (used : 0 < visits P q) : 0 < ends P q := by
  by_contra! none
  obtain ⟨w,hw,seen⟩ := visits_pos used
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hw
  rw [ends_cons] at none
  have ne : w.finish ≠ q := by
    intro eq
    rw [delta,ite_eq_left eq] at none
    omega
  obtain ⟨z,start,last,short,le⟩ := w.truncate seen ne
  have other : Routes s B C (z ::ₘ Q) := by
    constructor
    · intro v
      rw [starts_cons,start,← starts_cons]
      exact run.first _
    · intro v
      rw [ends_cons,last]
      by_cases eq : q=v
      · subst v
        rw [delta,ite_eq_left rfl]
        omega
      · rw [delta,ite_eq_right eq,zero_add]
        have hi := run.last v
        rw [ends_cons] at hi
        omega
    · intro v
      rw [visits_cons]
      exact (Nat.add_le_add_right (le v) _).trans (by rw [← visits_cons]; exact run.count _)
  have bound := minimal _ other
  rw [cost_cons,cost_cons] at bound
  omega

variable [Fintype G]

theorem Routes.cost_le (run : Routes s B C P) (minimal : Minimal s B C P)
    (bp : 0 < B) : cost P ≤ C * P.card := by
  rw [← visit_sum,← end_sum,mul_sum]
  apply sum_le_sum
  intro q _
  by_cases used : 0 < visits P q
  · exact (run.count q).trans (Nat.le_mul_of_pos_right _ (run.host minimal bp used))
  · omega

end ModularGame.Flow.Split
