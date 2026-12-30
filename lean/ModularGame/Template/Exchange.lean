import ModularGame.Template.Eligible
import ModularGame.Template.Coins

/-!
# One exact pool acquisition

The conditional selection in the finite tree is the limiting
accepted draw of the trade sampler. Its fee includes rejected tests.
The limit identity holds for every continuation payoff.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Template
open Hierarchy Mixing

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M : State G} {X : Finset G}

abbrev Pair (G : Type*) := State G × Finset G

structure Request (P : Problem G) (M : State G) (X : Finset G) where
  a : G
  j : G
  f : G → G → G
  next : G × G → Pair G
  fresh : freeCopy P M X a
  out : j ∉ M.S
  pair : ∀ h, (index M.S).Pairing (replacement M j a) h (f h)
  positive : 0 < (Trade.accepted (index M.S) (replacement M j a) j (eligible P M X a) f).card
  trace : ∀ z ∈ Trade.accepted (index M.S) (replacement M j a) j (eligible P M X a) f,
    ∃ i ∈ eligible P M X a, ∃ Q c,
      Trade.Exchange (index M.S) Q (replacement M j a) i j z.1 c ∧
      c ≤ Trade.charge (index M.S) (replacement M j a) z ∧
      Q.used = insert j (M.S.erase i) ∧ Represents Q (replacement M j a) (next z).1 ∧
      (next z).2 = insert (M.label i) X

theorem request (ok : Within P M) (small : X.card < P.p) (held : Held P M X) :
    Nonempty (Request P M X) := by
  obtain ⟨a,ha⟩ := free_copy ok small held
  obtain ⟨j,hj⟩ := free_index ok
  have v := index_valid hj a
  choose f pair using fun h => Matching.pairing_exists v h
  let L := replacement M j a
  let A := eligible P M X a
  let E := Trade.accepted (index M.S) L j A f
  have sub : A ⊆ (index M.S).used := filter_subset _ _
  have pos : 0 < E.card := by
    rw [show E.card = _ from Trade.count v pair sub j,v.card_holes]
    exact Nat.mul_pos (P.positive.trans_le ok.low)
      (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le (many_eligible ok small a)))
  have choose (z : G × G) : ∃ U : Pair G, z ∈ E →
      ∃ i ∈ A, ∃ Q c, Trade.Exchange (index M.S) Q L i j z.1 c ∧
      c ≤ Trade.charge (index M.S) L z ∧ Q.used = insert j (M.S.erase i) ∧
      Represents Q L U.1 ∧ U.2 = insert (M.label i) X := by
    by_cases hz : z ∈ E
    · obtain ⟨i,hi,Q,c,op,valid,used,le⟩ := Trade.accept v pair sub hj hz
      obtain ⟨N,rep⟩ := represent valid
      exact ⟨(N,insert (M.label i) X),fun _ => ⟨i,hi,Q,c,op,le,used,rep,rfl⟩⟩
    exact ⟨(M,X),fun h => (hz h).elim⟩
  choose next move using choose
  exact ⟨⟨a,j,f,next,ha,hj,pair,pos,move⟩⟩

namespace Request
variable (q : Request P M X)

def accept := Trade.accepted (index M.S) (replacement M q.j q.a) q.j (eligible P M X q.a) q.f
def toll (z : G × G) : ℝ := Trade.charge (index M.S) (replacement M q.j q.a) z
def price := Retry.mean (events (index M.S)) q.accept 1 q.toll

theorem price_nonneg : 0 ≤ q.price := by
  unfold price Retry.mean
  have h : 0 ≤ ∑ z ∈ q.accept, q.toll z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  positivity

def run : Law (Pair G) := .spend q.price q.price_nonneg
  (.draw _ q.accept q.positive (fun z => .atom (q.next z)))

theorem limit (pay : Pair G → ℝ) :
    Tendsto (Retry.truncate (events (index M.S)) q.accept 1
      (fun z => q.toll z + pay (q.next z))) atTop
      (nhds (q.run.cost + q.run.mean pay)) := by
  have h := Retry.limit (show q.accept ⊆ events (index M.S) from filter_subset _ _)
    q.positive 1 (fun z => q.toll z + pay (q.next z))
  simpa only [run,Law.cost,Law.mean,sum_const_zero,zero_div,add_zero,
    price,Retry.mean,sum_add_distrib,← add_assoc,add_div] using h

theorem succeeds : Tendsto (Retry.truncate (events (index M.S)) q.accept 0
    (fun _ => 1)) atTop (nhds 1) :=
  Retry.succeeds (filter_subset _ _) q.positive

theorem work (ok : Within P M) (small : X.card < P.p) :
    q.run.cost ≤ 8*(Fintype.card G:ℝ)/P.L := by
  have v := index_valid q.out q.a
  have sub : eligible P M X q.a ⊆ (index M.S).used := filter_subset _ _
  have le := Trade.retry_mean v q.pair sub q.j
  rw [v.card_holes] at le
  have count : (Fintype.card G:ℝ) ≤ 8*(eligible P M X q.a).card := by
    exact_mod_cast many_eligible ok small q.a
  have low : (P.L:ℝ) ≤ M.holes := Nat.cast_le.mpr ok.low
  have lp : 0 < (P.L:ℝ) := Nat.cast_pos.mpr P.positive
  have pos : 0 < ((eligible P M X q.a).card:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
      (Fintype.card_pos.trans_le (many_eligible ok small q.a)))
  have hp := lp.trans_le low
  simp only [run,Law.cost,sum_const_zero,zero_div,add_zero]
  apply le.trans
  change _ / (M.holes * ((eligible P M X q.a).card:ℝ)) ≤ _
  rw [div_le_div_iff₀ (mul_pos hp pos) lp]
  have z := mul_le_mul count low lp.le (by positivity)
  have := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) (Fintype.card G))
  linarith only [this]

theorem valid (ok : Within P M) (held : Held P M X) (u : Pair G) (h : q.run.reaches u) :
    Within P u.1 ∧ Held P u.1 u.2 ∧ u.2.card = X.card+1 ∧ u.1.error P.g = M.error P.g := by
  obtain ⟨z,hz,rfl⟩ := (show ∃ z ∈ q.accept, u = q.next z from h)
  obtain ⟨i,hi,Q,c,_,_,used,rep,eq⟩ := q.trace z hz
  have mem := (eligible_mem ok hi).1
  have holes : (q.next z).1.holes = M.holes := by
    unfold State.holes
    rw [rep.size,used,card_insert_of_notMem (fun hj => q.out (mem_erase.mp hj).2),
      card_erase_add_one mem]
  rw [eq]
  exact grow ok held q.fresh hi holes (changed_count q.out mem used rep)
end Request
end ModularGame.Template
