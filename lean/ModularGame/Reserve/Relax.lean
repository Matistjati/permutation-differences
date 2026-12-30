import ModularGame.Long.Preparation
import ModularGame.Reserve.Controller
import ModularGame.Reserve.Terminal

/-!
# One-sided acceptance comparisons

At a given state a wider acceptance test preserves a lower bound
on success. Subsequent trajectories can change.
The controller bound below applies even after the policy has diverged.
-/
open Finset
noncomputable section

namespace ModularGame.Long.Spin
open Samples Matching
variable {A B I G J : Type*} {valid : A → Prop} {valid' : B → Prop}

theorem test_mono {P Q : Prop} {b : P → Spin valid} {c : Q → Spin valid'}
    (h : ∀ i, ∃ j, (b i).mass ≤ (c j).mass) :
    (test P b).mass ≤ (test Q c).mass := by
  by_cases p : P
  · obtain ⟨q,H⟩ := h p
    simpa only [test,dite_eq_left p,dite_eq_left q] using H
  rw [test,dite_eq_right p]
  exact (test Q c).nn

theorem draw_mono [Fintype J] [Nonempty J] {b : J → Spin valid} {c : J → Spin valid'}
    (h : ∀ i, (b i).mass ≤ (c i).mass) : (draw b).mass ≤ (draw c).mass :=
  Samples.mono h

variable [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {j : ℕ}

theorem mixed_mono (ok : M.Valid x) (mp : 0 < M.holes.card)
    {b : Matching I G → Spin valid} {c : Matching I G → Spin valid'}
    (h : ∀ N, Shuffled x M j N → (b N).mass ≤ (c N).mass) :
    (mixed ok mp j b).mass ≤ (mixed ok mp j c).mass :=
  compare_shuffled h

end ModularGame.Long.Spin

namespace ModularGame.Reserve
open Long Matching
variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {n T w Λ L M F : ℕ} {a : Depot I} {x : I → G} {s : Phase I G}
  {good : Prop} {Y : Finset Idx} {b c : Methods I G}

/-- Every admitted trial of b can be replaced at the same state by
an admitted trial of c with at least the same mass and legal progress.
No stochastic domination of future states is required. -/
def Widens (a : Depot I) (x : I → G) (F L w Λ : ℕ) (b c : Methods I G) :=
  ∀ s j, Open a x F L w Λ s (j+1) → 2*L < s.Q.holes.card →
    ∀ Y, Offered a F L w Λ s Y →
      ∀ R t, b s Y R t → (∀ N, R N → Progresses a x L w Λ s Y N) →
        ∃ R' t', c s Y R' t' ∧ (∀ N, R' N → Progresses a x L w Λ s Y N) ∧ t.mass ≤ t'.mass

theorem Supplied.widen (old : Supplied a x F L w Λ good b)
    (wide : Widens a x F L w Λ b c) : Supplied a x F L w Λ good c := by
  intro s j ready more Y offer
  obtain ⟨R,t,yes,next,lower⟩ := old s j ready more Y offer
  obtain ⟨R',t',yes',next',le⟩ := wide s j ready more Y offer R t yes next
  exact ⟨R',t',yes',next',fun hg => (lower hg).trans le⟩

theorem wider_charged (size : Size n T w Λ L M F) (stock : Stocked a x F L w Λ)
    (laws : Supplied a x F L w Λ good b)
    (wide : Widens a x F L w Λ b c)
    (ready : Open a x F L w Λ s (blockCount L Λ))
    {fee : Phase I G → ℝ} {B : ℝ} (nn : 0 ≤ B)
    (pay : ∀ s, 0 ≤ fee s ∧ fee s ≤ B) :
    ∃ p cost K, (controller a x F L w Λ good c).Terminal fee s (blockCount L Λ) p cost K ∧
      0 ≤ p ∧ p ≤ 1 ∧ (good → 1/2 ≤ p) ∧ 0 ≤ cost ∧ cost ≤ blockCount L Λ * B := by
  obtain ⟨p,run,lo,hi,ok⟩ := schedule size stock (laws.widen wide) ready
  obtain ⟨cost,paid⟩ := run.charged fee
  obtain ⟨K,term⟩ := paid.terminal
  exact ⟨p,cost,K,term,lo,hi,ok,paid.bound nn (fun u _ _ _ => pay u)⟩

end ModularGame.Reserve
