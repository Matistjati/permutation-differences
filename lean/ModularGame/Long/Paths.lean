import ModularGame.Long.Cut

/-!
# Short continuations avoiding all unused destinations

The discarded count is bounded even when the unused set is chosen
after observing the integral flow.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Flow Flow.Split

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {D : Finset G} {σ : Equiv.Perm G} {s : G → ℕ} {F B C j : ℕ}
  {H N P : ℝ} {g : G → ℝ} {f : Arc G → ℕ}

def clear (Q : Multiset (Journey D σ)) (U : Finset G) :=
  Q.filter (fun w => ∀ q ∈ U, w.visits q = 0)

theorem clear_size (Q : Multiset (Journey D σ)) (U : Finset G) :
    (clear Q U).card ≤ Q.card ∧ Q.card ≤ (clear Q U).card + ∑ q ∈ U, visits Q q := by
  induction Q using Multiset.induction_on with
  | empty => simp [clear]
  | cons w Q ih =>
    simp only [Multiset.card_cons,visits_cons,sum_add_distrib]
    by_cases ok : ∀ q ∈ U, w.visits q = 0
    · have eq : clear (w ::ₘ Q) U = w ::ₘ clear Q U := Multiset.filter_cons_of_pos _ ok
      rw [eq,Multiset.card_cons]
      omega
    have eq : clear (w ::ₘ Q) U = clear Q U := Multiset.filter_cons_of_neg _ ok
    rw [eq]
    push Not at ok
    obtain ⟨q,hq,pos⟩ := ok
    have le := (Nat.pos_of_ne_zero pos).trans_le
      (single_le_sum (f:=fun a => w.visits a) (fun _ _ => Nat.zero_le _) hq)
    omega

theorem clear_le (Q : Multiset (Journey D σ)) (U : Finset G) (f : Journey D σ → ℕ) :
    ((clear Q U).map f).sum ≤ (Q.map f).sum := by
  induction Q using Multiset.induction_on with
  | empty => simp [clear]
  | cons w Q ih =>
    by_cases ok : ∀ q ∈ U, w.visits q = 0
    · have eq : clear (w ::ₘ Q) U = w ::ₘ clear Q U := Multiset.filter_cons_of_pos _ ok
      rw [eq]
      simpa using ih
    have eq : clear (w ::ₘ Q) U = clear Q U := Multiset.filter_cons_of_neg _ ok
    rw [eq,Multiset.map_cons,Multiset.sum_cons]
    exact ih.trans (Nat.le_add_left _ _)

theorem clear_mem {Q : Multiset (Journey D σ)} {U : Finset G} {w : Journey D σ}
    (hw : w ∈ clear Q U) : w ∈ Q ∧ ∀ q ∈ U, w.visits q = 0 := Multiset.mem_filter.mp hw

variable [Fintype G]

structure Paths (s : G → ℕ) (D U : Finset G) (F B C : ℕ) (σ : Equiv.Perm G)
    (Q : Multiset (Journey D σ)) : Prop where
  many : 3*F ≤ 4*(Q.card + U.card*C)
  size : Q.card ≤ F
  short : ∀ w ∈ Q, w.length ≤ 4*C
  simple : ∀ w ∈ Q, ∀ q, w.visits q ≤ 1
  occupied : ∀ w ∈ Q, ∀ q ∈ U, w.visits q = 0
  first : ∀ v, starts Q v ≤ s v
  last : ∀ v, ends Q v ≤ B
  count : ∀ v, visits Q v ≤ C
  squared : ∑ v, (visits Q v)^2 ≤ F*C^2
  terminal : ∑ v, (ends Q v)^2 ≤ F*B

theorem paths (ok : (graph s D F B C σ).Circulation f) (bp : 0 < B) (cp : 0 < C)
    (U : Finset G) : ∃ Q, Paths s D U F B C σ Q := by
  obtain ⟨P,first,last,count⟩ := (balance ok).decompose
  have decomposed : Routes (fun q => f (feed q)) B C P :=
    ⟨first,fun q => (last q).trans (ok.bounded (drain q)),
      fun q => (count q).trans (ok.bounded (gate q))⟩
  obtain ⟨Q,run,minimal⟩ := decomposed.minimize
  have size : Q.card = F := by
    rw [← start_sum,sum_congr rfl (fun q _ => run.first q),total ok]
  let T := clear (kept Q C) U
  have small : T.card ≤ F := (clear_size _ _).1.trans ((kept_count Q C).1.trans size.le)
  have mono (u : Journey D σ → ℕ) : (T.map u).sum ≤ (Q.map u).sum :=
    (clear_le _ _ _).trans (kept_le _ _ _)
  have terminal (v : G) : ends T v ≤ B := (mono (fun w => delta w.finish v)).trans (run.last v)
  have visits_le (v : G) : visits T v ≤ C := (mono (fun w => w.visits v)).trans (run.count v)
  refine ⟨T,?_,small,?_,?_,?_,?_,terminal,visits_le,?_,?_⟩
  · have lost : ∑ q ∈ U, visits (kept Q C) q ≤ U.card*C := by
      simpa only [smul_eq_mul] using sum_le_card_nsmul U (visits (kept Q C)) C
        (fun q _ => (kept_le Q C (fun w => w.visits q)).trans (run.count q))
    rw [← size]
    exact (run.many minimal bp cp).trans (Nat.mul_le_mul_left _
      ((clear_size _ _).2.trans (Nat.add_le_add_left lost _)))
  · intro w hw
    exact (Multiset.mem_filter.mp (clear_mem hw).1).2
  · intro w hw
    exact run.simple minimal w (Multiset.mem_filter.mp (clear_mem hw).1).1
  · exact fun _ hw => (clear_mem hw).2
  · intro v
    exact (mono (fun w => delta w.start v)).trans
      ((run.first v).le.trans (ok.bounded (feed v)))
  · rw [← size]
    apply le_trans _ (run.squared minimal bp)
    exact sum_le_sum fun v _ => Nat.pow_le_pow_left (mono (fun w => w.visits v)) _
  calc
    _ ≤ ∑ v, ends T v * B := sum_le_sum (fun v _ => by rw [sq]; exact Nat.mul_le_mul_left _ (terminal v))
    _ = T.card*B := by rw [← sum_mul,end_sum]
    _ ≤ F*B := Nat.mul_le_mul_right _ small

theorem Chain.paths (run : Chain D N H (fun q => s q) g j)
    (np : 0 < N) (hp : 0 ≤ H) (last : energy g ≤ N*P)
    (room : (F:ℝ)+N/8 ≤ ∑ q, (s q:ℝ)) (sink : 2*(j+1:ℝ)*P ≤ B)
    (gate : (B:ℝ)+2*j*(j+1:ℝ)*H ≤ C)
    (bp : 0 < B) (cp : 0 < C) (σ : Equiv.Perm G) (U : Finset G) :
    ∃ Q, Paths s D U F B C σ Q := by
  obtain ⟨_,ok⟩ := run.integral np hp last room sink gate σ
  exact Long.paths ok bp cp U

end ModularGame.Long
