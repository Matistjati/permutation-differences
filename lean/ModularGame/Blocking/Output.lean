import ModularGame.Blocking.Run
import ModularGame.Blocking.Stack
import ModularGame.Long.Paths

/-!
# Recovering simple walks and bounding their volume

Decompose a flow using the split-network balances. The extraction
charge counts the positive arcs spent, plus the processing and
popping of stack entries. A separate global table scan suffices to
charge depleted arcs.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {j b : ℕ} {f : Arc G → ℕ}

structure Output (N : Data G) (f : Arc G → ℕ) (j : ℕ)
    (Q : Multiset (Journey N.D N.σ)) (b : ℕ) : Prop where
  extract : ∃ P : Multiset (Journey N.D N.σ), ∃ t,
    (∀ v, starts P v=f (feed v)) ∧ (∀ v, ends P v ≤ f (drain v)) ∧
    (∀ v, visits P v ≤ f (gate v)) ∧ Stacks P Q t ∧ b=(∑ e, f e)+t
  size : Q.card=j
  first : ∀ v, starts Q v ≤ N.s v
  last : ∀ v, ends Q v ≤ N.B
  count : ∀ v, visits Q v ≤ N.C
  simple : ∀ w ∈ Q, ∀ v, w.visits v ≤ 1
  total : cost Q ≤ j*N.C
  charge : b ≤ 6*j*N.C

theorem output (h : Sound N j f) : ∃ Q b, Output N f j Q b := by
  obtain ⟨P,first,last,count⟩ := (Long.balance h.valid).decompose
  obtain ⟨Q,t,stack⟩ := erase_all P
  obtain ⟨fst,lst,price,vis,once⟩ := stack.bound
  have original : cost P ≤ j*N.C := by
    rw [← visit_sum]
    exact (sum_le_sum (fun q _ => count q)).trans h.gate_total
  refine ⟨Q,_,⟨P,t,first,last,count,stack,rfl⟩,?_,?_,?_,?_,once,?_,?_⟩
  · rw [← start_sum,sum_congr rfl (fun q _ => (fst q).trans (first q)),Long.total h.valid]
  · intro v
    rw [fst,first]
    exact h.valid.bounded (feed v)
  · intro v
    rw [lst]
    exact (last v).trans (h.valid.bounded (drain v))
  · exact fun v => ((vis v).trans (count v)).trans (h.valid.bounded (gate v))
  · rw [← visit_sum]
    exact (sum_le_sum (fun q _ => (vis q).trans (count q))).trans h.gate_total
  have units := Nat.le_mul_of_pos_right j N.cp
  linarith only [original,price,units,total_mass h,Nat.zero_le (cost Q)]

theorem Output.paths {Q : Multiset (Journey N.D N.σ)} (h : Output N f j Q b)
    (U : Finset G) :
    Long.Paths N.s N.D U j N.B N.C N.σ (Long.clear (kept Q N.C) U) := by
  let T := Long.clear (kept Q N.C) U
  have small : T.card ≤ j :=
    (Long.clear_size _ _).1.trans ((kept_count Q N.C).1.trans h.size.le)
  have mono (u : Journey N.D N.σ → ℕ) : (T.map u).sum ≤ (Q.map u).sum :=
    (Long.clear_le _ _ _).trans (kept_le _ _ _)
  have terminal (v : G) : ends T v ≤ N.B :=
    (mono (fun w => Flow.Split.delta w.finish v)).trans (h.last v)
  have visits_le (v : G) : visits T v ≤ N.C :=
    (mono (fun w => w.visits v)).trans (h.count v)
  refine ⟨?_,small,?_,?_,?_,?_,terminal,visits_le,?_,?_⟩
  · have lost : ∑ q ∈ U, visits (kept Q N.C) q ≤ U.card*N.C := by
      simpa only [smul_eq_mul] using sum_le_card_nsmul U (visits (kept Q N.C)) N.C
        (fun q _ => (kept_le Q N.C (fun w => w.visits q)).trans (h.count q))
    have enough : 3*j ≤ 4*(kept Q N.C).card := by
      apply Nat.le_of_mul_le_mul_left _ N.cp
      have price := (kept_count Q N.C).2
      rw [h.size] at price
      linarith only [price,h.total]
    exact enough.trans (Nat.mul_le_mul_left _
      ((Long.clear_size _ _).2.trans (Nat.add_le_add_left lost _)))
  · intro w hw
    exact (Multiset.mem_filter.mp (Long.clear_mem hw).1).2
  · intro w hw
    exact h.simple w (Multiset.mem_filter.mp (Long.clear_mem hw).1).1
  · exact fun _ hw => (Long.clear_mem hw).2
  · exact fun v => (mono (fun w => Flow.Split.delta w.start v)).trans (h.first v)
  · calc
      _ ≤ ∑ v, visits Q v * N.C := sum_le_sum (fun v _ => by
        rw [sq]
        exact Nat.mul_le_mul (mono (fun w => w.visits v)) (visits_le v))
      _ = cost Q*N.C := by rw [← sum_mul,visit_sum]
      _ ≤ j*N.C*N.C := Nat.mul_le_mul_right _ h.total
      _ = _ := by ring
  calc
    _ ≤ ∑ v, ends T v * N.B := sum_le_sum (fun v _ => by
      rw [sq]
      exact Nat.mul_le_mul_left _ (terminal v))
    _ = T.card*N.B := by rw [← sum_mul,end_sum]
    _ ≤ j*N.B := Nat.mul_le_mul_right _ small

end ModularGame.Blocking
