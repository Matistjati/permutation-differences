import ModularGame.Hierarchy.Rule
import ModularGame.IteratedRetry

/-!
# Retry law for inspection tickets

Flattening gives a uniform finite draw. Every draw of positive
mass and zero progress leaves the state unchanged. The cost of
a draw can depend on its ticket. Replacing the ticket cost by
its unconditional average inside the recursion changes none
of the finite truncated expectations.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

abbrev Atom (G : Type*) := Σ _ : Coin G, ℕ

namespace Draw

variable {G : Type*}

def flat (q : Draw G) : Finset (Atom G) := q.outcomes.sigma (fun c => range (q.weight c))

theorem card (q : Draw G) : q.flat.card = q.den := by simp [flat,den,card_sigma]

theorem expand (q : Draw G) (f : Coin G → ℕ) :
    ∑ a ∈ q.flat, f a.1 = q.sum f := by
  simp [flat,Finset.sum_sigma,sum,Finset.sum_const,smul_eq_mul]

theorem inside {q : Draw G} {a : Atom G} (ha : a ∈ q.flat) : a.1 ∈ q.outcomes :=
  (mem_sigma.mp ha).1

theorem positive {q : Draw G} {a : Atom G} (ha : a ∈ q.flat) : 0 < q.weight a.1 :=
  (Nat.zero_le _).trans_lt (mem_range.mp (mem_sigma.mp ha).2)

def fee (q : Draw G) := (q.sum q.cost:ℝ) / q.den

theorem fee_total {q : Draw G} (pos : 0 < q.den) :
    (q.flat.card:ℝ)*q.fee = q.sum q.cost := by
  rw [card,fee,mul_div_cancel₀ _ (show (q.den:ℝ) ≠ 0 by positivity)]

variable [Fintype G] [DecidableEq G] [AddCommGroup G]
  {M : State G} {g : G → ℕ} {q : Draw G}

def good (q : Draw G) (M : State G) (g : G → ℕ) :=
  q.flat.filter (fun a => (q.next a.1).error g < M.error g)

theorem sub (q : Draw G) (M : State G) (g : G → ℕ) : q.good M g ⊆ q.flat :=
  filter_subset _ _

theorem less {a : Atom G} (ha : a ∈ q.good M g) :
    (q.next a.1).error g < M.error g := (mem_filter.mp ha).2

theorem gain_total (q : Draw G) (M : State G) (g : G → ℕ) :
    ∑ a ∈ q.good M g, q.gain M g a.1 = q.sum (q.gain M g) := by
  rw [← expand]
  apply sum_subset (sub _ _ _)
  intro a ha out
  exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => out (mem_filter.mpr ⟨ha,h⟩))

def retry (q : Draw G) (M : State G) (g : G → ℕ) (c : Atom G → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => (∑ a ∈ q.flat, ((q.cost a.1:ℝ) +
    if a ∈ q.good M g then c a else q.retry M g c t)) / q.den

theorem retry_eq (pos : 0 < q.den) (M : State G) (g : G → ℕ)
    (c : Atom G → ℝ) (t : ℕ) :
    q.retry M g c t = Retry.truncate q.flat (q.good M g) q.fee c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [retry,Retry.truncate,ih,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul,fee_total pos,← Nat.cast_sum,expand,card]

end Draw

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {M : State G} {g : G → ℕ} {q : Draw G} {L D h : ℕ} {P : Profile G L}

theorem TrialBound.success (b : TrialBound M g L h q) (ep : 0 < M.error g) :
    0 < (q.good M g).card := by
  have work : 0 < q.sum q.cost := by
    rw [← q.expand]
    exact sum_pos (fun a ha => b.work _ (Draw.inside ha))
      (card_pos.mp (by rw [q.card]; exact b.positive))
  have gain : 0 < q.sum (q.gain M g) :=
    Nat.pos_of_mul_pos_left ((Nat.mul_pos work ep).trans_le b.pay)
  rw [← q.gain_total] at gain
  by_contra! h
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty] at gain
  exact gain.false

theorem Rule.failed (rule : Rule P D M q) {a : Atom G} (ha : a ∈ q.flat)
    (bad : a ∉ q.good M (P.allow D)) : q.next a.1 = M := by
  have le : M.error (P.allow D) ≤ (q.next a.1).error (P.allow D) :=
    le_of_not_gt fun h => bad (mem_filter.mpr ⟨ha,h⟩)
  have mem := Draw.inside ha
  have pos := Draw.positive ha
  cases rule with
  | erase one v active =>
    let g := P.allow D
    let N := State.mk (M.S.erase v) M.σ
    have hv := (mem_filter.mp active).1
    have sub : ({v} : Finset G) ⊆ M.S := singleton_subset_iff.mpr hv
    have fall : Fall M N g {v} := by
      intro d
      have eq := degree_diff sub M.label d
      rw [sdiff_singleton_eq_erase] at eq
      exact eq.le.trans (Nat.le_add_right _ _)
    have h := fall.drop sub 1
    simp [g,active] at h
    change M.error (P.allow D) ≤ N.error (P.allow D) at le
    omega
  | @sample p many ok =>
    rcases a with ⟨⟨t,_|a⟩,j⟩
    · rfl
    have inside : a ∈ p.packets := by
      simpa [Plan.pile] using (mem_product.mp mem).2
    have step := (ok.legal a inside).2.progress
    change 0 < p.visits a at pos
    simp only [Plan.draw,Plan.after] at le ⊢
    split
    next ht =>
      rw [ite_eq_left ht] at le
      omega
    rfl

end ModularGame.Hierarchy
