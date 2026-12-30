import ModularGame.Template.Flat

/-!
# Mixing the inverse assignment

Negating labels and swapping sources and destinations converts
holes of the inverse to unused destinations of the original.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy Matching

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M N : State G} {X : Finset G} {Q : Matching G G}

def rev (M : State G) := (index M.S).inverse M.label

omit [Fintype G] [DecidableEq G] in
theorem rev_valid (M : State G) : (rev M).Valid (-M.label) :=
  (dual_inverse _ _).valid (M.valid M.S)

theorem rev_size (M : State G) : (rev M).holes.card = M.holes :=
  (rev_valid M).card_holes

theorem rev_pos (ok : Within P M) : 0 < (rev M).holes.card :=
  (P.positive.trans_le ok.low).trans_eq (rev_size M).symm

def shaken (P : Problem G) (M : State G) :=
  randomize (-M.label) (Few.steps (rev M).holes.card P.w) (rev M)

omit [Fintype G] [DecidableEq G] in
theorem back_valid (ok : Q.Valid (-M.label)) :
    (Q.inverse (-M.label)).Valid M.label := by
  simpa only [neg_neg] using (dual_inverse _ _).valid ok

def back (M : State G) (Q : Matching G G) :=
  if h : Q.Valid (-M.label) then (represent (back_valid h)).choose else M

def reset (P : Problem G) (M : State G) : Law (State G) :=
  (shaken P M).bind fun Q => .atom (back M Q)

theorem restored (ok : Within P M) (h : (shaken P M).reaches Q) :
    (∀ d, (back M Q).count d = M.count d) ∧ (back M Q).holes = M.holes ∧
    unused (back M Q) = Q.holes := by
  obtain ⟨c,run⟩ := steps_trace (rev_valid M) (rev_pos ok) h
  obtain ⟨valid,used⟩ := run.valid (rev_valid M)
  have rep : Represents (Q.inverse (-M.label)) M.label (back M Q) := by
    rw [back,dite_eq_left valid]
    exact (represent (back_valid valid)).choose_spec
  have same : (Q.inverse (-M.label)).used = M.S := used
  refine ⟨fun d => ?_,?_,?_⟩
  · rw [rep.count,same]; rfl
  · rw [State.holes,rep.size,same]; rfl
  rw [rep.vacant]
  have e := (dual_inverse Q (-M.label)).symm.holes
  simpa only [neg_neg] using e.symm

theorem reset_valid (ready : Ready P M X) (h : (reset P M).reaches N) :
    Ready P N X ∧ N.error P.g = M.error P.g := by
  obtain ⟨Q,hq,e⟩ := (Law.reaches_bind _ _ _).mp h
  change N=back M Q at e
  subst N
  obtain ⟨same,holes,_⟩ := restored ready.ok hq
  have gap (d : G) : (back M Q).gap P.g d = M.gap P.g d := by rw [State.gap,same]; rfl
  exact ⟨⟨ready.ok.retain holes gap,fun d => by rw [same]; exact ready.held d,ready.size⟩,
    sum_congr rfl fun d _ => gap d⟩

theorem reset_cost (ok : Within P M) : (reset P M).cost ≤ (16:ℝ)*Fintype.card G*P.w := by
  rw [reset,Law.cost_bind]
  simp only [Law.cost,Law.mean_const,add_zero]
  rw [shaken,steps_cost (rev_valid M) (rev_pos ok)]
  exact Few.flip_work (rev_valid M) (rev_pos ok) P.w

theorem reset_success (q : Ready P M X) :
    1/2 ≤ (reset P M).prob (fun N => Prepared (unused N) X P.W) := by
  let l := shaken P M
  let g (Q : Matching G G) : ℝ := if Prepared (unused (back M Q)) X P.W then 1 else 0
  let f := failure P X (rev M).holes.card
  have fee : l.mean f ≤ 1/2 := tails (rev_valid M) (rev_pos q.ok) q.size
    ((rev_size M).le.trans q.ok.high)
  have each (Q : Matching G G) (h : l.reaches Q) : 1 ≤ g Q + f Q := by
    obtain ⟨_,holes,eq⟩ := restored q.ok h
    have card : Q.holes.card = (rev M).holes.card := by
      rw [← eq,unused_card,holes,rev_size]
    unfold g f failure
    rw [eq]
    split
    · split <;> norm_num
    next bad =>
      split
      next good =>
        refine (bad ⟨P.widthPos,card_pos.mp (q.size.symm ▸ P.poolPos),
          ?_,?_,good.1,?_⟩).elim
        · rw [card,rev_size,q.size]
          exact P.pool_le.trans q.ok.low
        · rw [card,rev_size,q.size]
          exact q.ok.high.trans P.upperRatio
        rw [card]
        exact good.2
      norm_num
  have low := l.lower each
  rw [Law.add] at low
  rw [Law.prob,reset,Law.mean_bind]
  change 1/2 ≤ l.mean g
  linarith

end ModularGame.Template
