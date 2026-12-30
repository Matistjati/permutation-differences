import ModularGame.Reserve.Phase

/-!
# Scheduling all three sorts of trial

Every phase has at most L Λ² trials. Initially charged harmonic
credit bounds the probability of using them all before reaching
the correction phase. The bound is needed only for good samples,
but the procedure and the unconditional validity of its output
are required for every sample.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Long Matching Samples

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {n T w Λ L M F k : ℕ} {a : Depot I} {x : I → G} {s : Phase I G}
  {Y : Finset Idx} {Q N : Matching I G}

def Progresses (a : Depot I) (x : I → G) (L w Λ : ℕ) (s : Phase I G)
    (Y : Finset Idx) (N : Matching I G) :=
  Outcome s.Q x w (s.Q.holes.card ⌈/⌉ L) (L*Λ) (Pays s.X s.Z a.blocks Y (Scale.time w)) N

abbrev Methods (I G : Type*) :=
  Phase I G → Finset Idx → (R : Matching I G → Prop) → Spin R → Prop

def Supplied (a : Depot I) (x : I → G) (F L w Λ : ℕ) (good : Prop) (methods : Methods I G) :=
  ∀ s k, Open a x F L w Λ s (k+1) → 2*L < s.Q.holes.card →
    ∀ Y, Offered a F L w Λ s Y →
      ∃ (R : Matching I G → Prop) (trial : Spin R), methods s Y R trial ∧
        (∀ N, R N → Progresses a x L w Λ s Y N) ∧ (good → 1/64 ≤ trial.mass)

def controller (a : Depot I) (x : I → G) (F L w Λ : ℕ)
    (good : Prop) (methods : Methods I G) : Policy (Phase I G) (Matching I G) where
  ready := Open a x F L w Λ
  done := fun s => s.Q.holes.card ≤ 2*L
  bank := fun s => Few.credit (L*Λ) s.Q.holes.card
  nn := fun _ => Few.credit_nonneg _ _
  good := good
  offer := fun s R trial => ∃ Y, Offered a F L w Λ s Y ∧ methods s Y R trial ∧
    ∀ N, R N → Progresses a x L w Λ s Y N
  step := fun s N t => t.Q = N ∧ ∃ Y, Offered a F L w Λ s Y ∧
    Progresses a x L w Λ s Y N ∧ ∃ A C D,
      Withdraw s.X s.Z a.blocks Y (Scale.time w) (s.Q.holes.card-N.holes.card) A C D ∧
      N.used ⊆ s.Q.used ∪ (A ∪ C ∪ middle a.blocks D) ∧ t = after s N A C D

theorem floor_after {m r L : ℕ} (big : 2 ≤ L) (more : 2*L < m)
    (small : m-r ≤ m ⌈/⌉ L) : L ≤ r := by
  have cap : m ⌈/⌉ L ≤ m-L := by
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < L)).mpr
    exact (by omega : m ≤ 2*(m-L)).trans (Nat.mul_le_mul_right _ big)
  omega

variable {good : Prop} {methods : Methods I G} {p : ℝ}

theorem enabled (size : Size n T w Λ L M F) (stock : Stocked a x F L w Λ)
    (laws : Supplied a x F L w Λ good methods) :
    (controller a x F L w Λ good methods).Available := by
  intro s k ready active
  change Open a x F L w Λ s (k+1) at ready
  have more : 2*L < s.Q.holes.card := lt_of_not_ge active
  obtain ⟨Y,sub,draw⟩ := Pattern.pick size more ready.ceiling ready.funds
  have offer : Offered a F L w Λ s Y := ⟨sub,draw⟩
  obtain ⟨R,t,methodsOk,acts,prob⟩ := laws s k ready more Y offer
  refine ⟨R,t,⟨Y,offer,methodsOk,acts⟩,prob,ready.back,?_⟩
  intro N hN
  obtain ⟨ok,lt,cap,_,bank,A,C,D,info,incl⟩ := paid_outcome (acts N hN)
  have := size.tall
  exact ⟨after s N A C D, ⟨rfl,Y,offer,acts N hN,A,C,D,info,incl,rfl⟩,
    ready.update stock offer (by omega) ok (floor_after (by omega) more cap) lt info incl,bank⟩

theorem Size.start_credit (h : Size n T w Λ L M F) (le : k ≤ startHoles F L) :
    128 * Few.credit (L*Λ) k ≤ (blockCount L Λ:ℝ) := by
  have num : 256*w ≤ Λ := by
    have low : 256 ≤ w := by have := h.wp; omega
    exact (Nat.mul_le_mul_right _ low).trans (by rw [← sq]; exact h.logs (by decide))
  have cmp : 128*(2*(L*Λ)*w) ≤ blockCount L Λ := by
    unfold blockCount
    linarith only [Nat.mul_le_mul_left (L*Λ) num]
  have cr := Few.credit_bound h.wp' (le.trans (h.start_cap.trans h.big.le)) (L*Λ)
  apply (mul_le_mul_of_nonneg_left cr (by norm_num : (0:ℝ) ≤ 128)).trans
  exact_mod_cast cmp

theorem schedule (size : Size n T w Λ L M F) (stock : Stocked a x F L w Λ)
    (laws : Supplied a x F L w Λ good methods)
    (ready : Open a x F L w Λ s (blockCount L Λ)) :
    ∃ p, (controller a x F L w Λ good methods).Run s (blockCount L Λ) p ∧
      0 ≤ p ∧ p ≤ 1 ∧ (good → 1/2 ≤ p) := by
  obtain ⟨p,run⟩ := Policy.run (s := s) (k := blockCount L Λ) (enabled size stock laws) ready
  refine ⟨p,run,run.bounds.1,run.bounds.2.1,fun hg => run.success hg ?_ (size.start_credit ready.ceiling)⟩
  exact Nat.mul_pos size.lp (pow_pos size.pos _)

end ModularGame.Reserve
