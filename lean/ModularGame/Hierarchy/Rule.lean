import ModularGame.Hierarchy.Trial

/-!
# One legal trial and its work to gain inequality

The denominator and both expectations are computed from the finite
trial law. There is no assumption about the success probability.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {M : State G} {D r L h : ℕ} {g : G → ℕ} {p : Plan M g D r}

theorem Plan.Valid.gain_at (v : p.Valid) (L : ℕ) {i : ℕ} (hi : i < p.k+2) :
    let w (j : Node G) := p.visits ⟨i,j⟩
    quota (Fintype.card G) L (M.error g) p.k i * (∑ j ∈ nodes (p.row i), w j * min (w j) r) ≤
      (p.draw L).sum ((p.draw L).gain M g) := by
  intro w
  let q := p.draw L
  let u := quota (Fintype.card G) L (M.error g) p.k i
  let f (t : ℕ) (a : Option (Packet G)) := p.mult a * q.gain M g (t,a)
  have line (t : ℕ) (_ : t ∈ range (tickets (M.error g) p.k)) :
      (if t < u then ∑ j ∈ nodes (p.row i), w j * min (w j) r else 0) ≤
      ∑ a ∈ p.pile, f t a := by
    split
    next ht =>
      rw [Plan.pile,sum_insert (by simp),sum_image (Option.some_injective _ |>.injOn),
        Plan.packets,sum_sigma]
      apply le_trans _ (Nat.le_add_left _ _)
      apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
      apply sum_le_sum
      intro j hj
      have ok : (⟨i,j⟩ : Packet G) ∈ p.packets := mem_sigma.mpr ⟨mem_range.mpr hi,hj⟩
      have le := (v.legal _ ok).2.progress
      change p.visits ⟨i,j⟩ * min (p.visits ⟨i,j⟩) r ≤ p.visits ⟨i,j⟩ *
        (M.error g - (p.after L t (some ⟨i,j⟩)).error g)
      rw [Plan.after,ite_eq_left ht]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.zero_le _
  have bound := sum_le_sum line
  rw [below (quota_le _ _ _ _ _)] at bound
  unfold Draw.sum
  rw [show (p.draw L).outcomes = range (tickets (M.error g) p.k) ×ˢ p.pile from rfl,sum_product]
  exact bound

theorem Plan.Valid.gain (v : p.Valid) (small : D ≤ Fintype.card G) (lp : 0 < L)
    (rp : 0 < r) (cap : M.error g ≤ 3*L*r)
    (abundant : 2*Fintype.card G*M.error g ≤ 3*(D*(M.active g r).card)*L)
    (plenty : 2*Fintype.card G*(r-1) < D*(M.active g r).card) :
    (p.draw L).den ≤ 192*(p.k+2)^2*(p.draw L).sum ((p.draw L).gain M g) := by
  obtain ⟨i,hi,le⟩ := v.forest.gain v.size v.scale small lp rp cap abundant plenty
  rw [v.den,mul_comm]
  apply le.trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (v.gain_at L hi)

def rate (n L h : ℕ) := 384*(h+2)^4*n*L

structure TrialBound (M : State G) (g : G → ℕ) (L h : ℕ) (q : Draw G) : Prop where
  positive : 0 < q.den
  work : ∀ a ∈ q.outcomes, 0 < q.cost a
  legal : ∀ a ∈ q.outcomes, ∃ w, Improves M (q.next a) g (cutoff (M.error g) L) w
  pay : q.sum q.cost * M.error g ≤ rate (Fintype.card G) L h * q.sum (q.gain M g)

variable {P : Profile G L} {q : Draw G}

inductive Rule (P : Profile G L) (D : ℕ) (M : State G) : Draw G → Prop
  | erase (one : cutoff (M.error (P.allow D)) L = 1)
      (v : G) (active : v ∈ M.active (P.allow D) 1) :
      Rule P D M (point ⟨M.S.erase v,M.σ⟩ L)
  | sample {p : Plan M (P.allow D) D (cutoff (M.error (P.allow D)) L)}
      (many : 2 ≤ cutoff (M.error (P.allow D)) L) (ok : p.Valid) :
      Rule P D M (p.draw L)

theorem rule_exists (P : Profile G L) (dp : 0 < D) (ep : 0 < M.error (P.allow D)) :
    ∃ q, Rule P D M q := by
  rcases Nat.eq_or_lt_of_le (cutoff_bounds ep P.lp).1 with eq|lt
  · obtain ⟨v,hv,_⟩ := single_drop ep
    exact ⟨_,.erase eq.symm v hv⟩
  obtain ⟨x,sup⟩ := P.deficits D M
  obtain ⟨p,hp⟩ := Plan.prepare dp sup (cutoff (M.error (P.allow D)) L)
  exact ⟨_,.sample lt hp⟩

theorem Rule.bound (rule : Rule P D M q) (limit : Limit P D M) (small : D ≤ Fintype.card G)
    (large : Fintype.card G < 2^h) (ep : 0 < M.error (P.allow D)) :
    TrialBound M (P.allow D) L h q := by
  obtain ⟨rp,cap,_⟩ := cutoff_bounds ep P.lp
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
    have op : Improves M N g 1 1 := by
      apply fall.improves sub _ card_erase_le (fun _ => ⟨(card_erase_add_one hv).ge,le_rfl⟩)
      simp [g,active]
    refine ⟨by simp [Draw.den,point],fun _ _ => P.lp,fun _ _ => ?_,?_⟩
    · rw [one]
      exact ⟨1,op⟩
    simp only [Draw.sum,point,sum_singleton,one_mul,Draw.gain]
    change L * M.error g ≤ rate (Fintype.card G) L h * (M.error g - N.error g)
    have unit : 0 < M.error g - N.error g := by have := op.progress; omega
    apply le_trans _ (Nat.le_mul_of_pos_right _ unit)
    unfold rate
    rw [mul_comm L,show 384*(h+2)^4*Fintype.card G*L =
      384*(h+2)^4*(Fintype.card G*L) by ring]
    exact (Nat.mul_le_mul_right L (M.error_bound g)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  | @sample p many ok =>
    obtain ⟨abundant,plenty⟩ := limit.abundance ep many
    have height : p.k ≤ h := by
      have lt : 2^p.k < 2^(h+1) := by
        rw [pow_succ']
        exact ok.scale.trans_lt (Nat.mul_lt_mul_of_pos_left (small.trans_lt large) (by decide))
      exact le_of_not_gt fun gt => lt.not_ge (Nat.pow_le_pow_right (by decide) gt)
    refine ⟨?_,?_,ok.step L,?_⟩
    · rw [ok.den,tickets]
      exact Nat.mul_pos (by positivity) ((Nat.zero_le _).trans_lt plenty)
    · intro a _
      exact Nat.add_pos_left P.lp _
    apply (ok.cost L).trans
    apply (Nat.mul_le_mul_left _ (ok.gain small P.lp rp cap abundant plenty)).trans
    unfold rate
    rw [show 2*(p.k+2)^2*Fintype.card G*L*(192*(p.k+2)^2*
        (p.draw L).sum ((p.draw L).gain M (P.allow D))) =
        384*(p.k+2)^4*Fintype.card G*L*(p.draw L).sum ((p.draw L).gain M (P.allow D))
        by ring]
    gcongr

end ModularGame.Hierarchy
