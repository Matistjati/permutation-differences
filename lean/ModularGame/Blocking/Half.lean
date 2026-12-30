import ModularGame.Blocking.Charge
import ModularGame.Blocking.Reference

/-!
# The partial-flow lemma

A run may stop at the cutoff without a witness. Every run starting
at zero has a bounded charge, regardless of success. With a witness
of value r the stopping value is exactly the desired one, for any
target with 3 (target - 1) ≤ 2 r. In particular this covers ⌈r/2⌉.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {r j t c goal : ℕ} {f a : Arc G → ℕ}

theorem Run.reaches (trace : Run N goal 0 (fun _ => 0) j f t c)
    (ref : Reference N r a) (limit : r ≤ N.F) (rp : 0 < r)
    (margin : 3*(goal-1) ≤ 2*r) : j=goal := by
  obtain ⟨_,ok⟩ := ref.tighten
  exact trace.succeeds (zero _) ok limit rp margin

set_option synthInstance.maxSize 512 in
structure Done (N : Data G) (goal j : ℕ) (Q : Multiset (Journey N.D N.σ)) : Prop where
  trace : ∃ f t c b, Run N goal 0 (fun _ => 0) j f t c ∧
    Sound N j f ∧ Output N f j Q b ∧ t ≤ 20*N.C ∧ charge N c b Q ≤ N.budget
  storage : (N.table univ).card ≤ Fintype.card G*(2*N.D.card+5)
  size : Q.card=j
  first : ∀ v, starts Q v ≤ N.s v
  last : ∀ v, ends Q v ≤ N.B
  count : ∀ v, visits Q v ≤ N.C
  simple : ∀ w ∈ Q, ∀ v, w.visits v ≤ 1
  total : cost Q ≤ j*N.C

theorem finish (fp : 0 < N.F) (trace : Run N goal 0 (fun _ => 0) j f t c) :
    ∃ Q, Done N goal j Q := by
  have ok := (trace.bound (zero _)).ok
  obtain ⟨Q,b,out⟩ := output ok
  exact ⟨Q,⟨f,t,c,b,trace,ok,out,trace.count (zero _),charged fp trace out⟩,
    N.storage,out.size,out.first,out.last,out.count,out.simple,out.total⟩

theorem attempt (N : Data G) (goal : ℕ) (fp : 0 < N.F) :
    ∃ j Q, Done N goal j Q ∧ j ≤ goal ∧
      (∀ r a, Reference N r a → r ≤ N.F → 0 < r → 3*(goal-1) ≤ 2*r → j=goal) := by
  obtain ⟨j,f,t,c,trace⟩ := run (zero N) (Nat.zero_le goal)
  obtain ⟨Q,out⟩ := finish fp trace
  exact ⟨j,Q,out,(trace.bound (zero _)).hi,fun _ _ => trace.reaches⟩

theorem partial_flow (ref : Reference N r a) (rp : 0 < r) (limit : r ≤ N.F) :
    ∃ Q, Done N ((r+1)/2) ((r+1)/2) Q ∧ r ≤ 2*Q.card := by
  obtain ⟨j,Q,out,_,hits⟩ := attempt N ((r+1)/2) (rp.trans_le limit)
  have eq := hits r a ref limit rp (by omega)
  subst j
  exact ⟨Q,out,by rw [out.size]; omega⟩

theorem from_cut (N : Data G) (rp : 0 < r) (limit : r ≤ N.F) (bc : N.B ≤ N.C)
    (bound : ∀ A : Finset G, (r:ℝ) + (∑ q ∈ A, (N.s q:ℝ)) ≤
      (∑ q, (N.s q:ℝ)) + N.B * A.card +
        ((N.C:ℝ)-N.B)*(Flow.boundary A N.D N.σ).card) :
    ∃ Q, Done N ((r+1)/2) ((r+1)/2) Q ∧ r ≤ 2*Q.card := by
  obtain ⟨a,h⟩ := Long.integral (fun A U => Long.cut A U N.σ bc (bound A))
  exact partial_flow (reference (N:=N) h limit) rp limit

theorem Done.paths {Q : Multiset (Journey N.D N.σ)} (h : Done N goal j Q) (U : Finset G) :
    Long.Paths N.s N.D U j N.B N.C N.σ (Long.clear (kept Q N.C) U) := by
  obtain ⟨_,_,_,_,_,_,out,_⟩ := h.trace
  exact out.paths U

end ModularGame.Blocking
