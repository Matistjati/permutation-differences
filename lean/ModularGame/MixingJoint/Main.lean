import ModularGame.MixingJoint.Tails

/-!
# Distribution of the holes

The same finite probability law witnesses the path history, the uniform
sample tuple, the mean work and the simultaneous event of Lemma 14.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.MixingJoint
open Mixing Support
open Few (steps decay)

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {j w : ℕ}

def Draw.Good (r : Draw I G j) (m w : ℕ) :=
  r.result.holes ⊆ r.seen ∧ Flat r.result.holes m w ∧ Spread r.result.holes m w

theorem simultaneous (ok : M.Valid x) (pos : 0 < M.holes.card)
    (wp : 0 < w) (big : Fintype.card G < 2^w) :
    1 - 1 / (Fintype.card G:ℝ)^6 ≤
      joint x (steps M.holes.card w) M
        (fun r => if r.Good M.holes.card w then 1 else 0) := by
  let m := M.holes.card
  let j := steps m w
  let yes (r : Draw I G j) : ℝ := if r.Good m w then 1 else 0
  let f (N : Matching I G) : ℝ := if Flat N.holes m w then 0 else 1
  let g (N : Matching I G) : ℝ := if Spread N.holes m w then 0 else 1
  have cmp (r : Draw I G j) (_ : History x M j r) :
      1 ≤ yes r + (r.missed + f r.result + g r.result) := by
    unfold yes Draw.Good Draw.missed f g
    split_ifs <;> norm_num
    all_goals tauto
  have h := law ok pos j
  have lower := h.mono (u:=fun _ => 1)
    (v:=fun r => yes r + (r.missed + f r.result + g r.result)) cmp
  rw [h.constant,one_mul,h.plus,h.plus,h.plus,matching,matching] at lower
  have miss : joint x j M Draw.missed ≤ decay w * M.holes.card := by
    obtain ⟨le,small⟩ := coverage ok pos j
    rw [show j = steps M.holes.card w by rfl,Few.bias_decay pos] at small
    exact le.trans small
  have upper := (add_le_add (add_le_add miss (flat_tail ok pos wp big))
    (spread_tail ok pos wp)).trans (error_bound Fintype.card_pos (card_le_univ _) wp big)
  exact sub_le_iff_le_add.mpr (lower.trans (add_le_add le_rfl upper))

/-- The properties of one experiment. The tuple has its full product law,
including order and repetitions. The charge counts one unit per reversal
in addition to one unit per old arc traversed. -/
structure Coupled (x : I → G) (M : Matching I G) (w : ℕ)
    (μ : (Draw I G (16*M.holes.card*w) → ℝ) → ℝ) : Prop where
  distribution : Moment (History x M (16*M.holes.card*w)) 1 μ
  preserves : ∀ r, History x M (16*M.holes.card*w) r →
    r.result.Valid x ∧ r.result.used = M.used ∧ r.result.holes.card = M.holes.card
  uniform : ∀ u : (Fin (16*M.holes.card*w) → G) → ℝ,
    μ (fun r => u r.sample) = (∑ s, u s) / (Fintype.card G:ℝ)^(16*M.holes.card*w)
  marginal : ∀ u : Matching I G → ℝ,
    μ (fun r => u r.result) = forecast x u (16*M.holes.card*w) M
  path_mean : μ (fun r => (r.work:ℝ)) = cost x (16*M.holes.card*w) M
  path_bound : μ (fun r => (r.work:ℝ)) ≤ 16 * (Fintype.card G:ℝ) * w
  charge : μ (fun r => ((r.work + 16*M.holes.card*w:ℕ):ℝ)) ≤ 32 * (Fintype.card G:ℝ) * w
  probability : 1 - 1 / (Fintype.card G:ℝ)^6 ≤
    μ (fun r => if r.Good M.holes.card w then 1 else 0)

theorem coupled (ok : M.Valid x) (pos : 0 < M.holes.card)
    (wp : 0 < w) (big : Fintype.card G < 2^w) :
    Coupled x M w (joint x (16*M.holes.card*w) M) := by
  let j := 16*M.holes.card*w
  have h := law ok pos j
  have arcs := (work ok pos j).le.trans (Few.flip_work ok pos w)
  refine ⟨h,fun _ hr => hr.valid ok,samples ok pos j,matching x M j,work ok pos j,arcs,
    ?_,simultaneous ok pos wp big⟩
  simp only [Nat.cast_add]
  rw [h.plus,h.constant,one_mul]
  have count : (j:ℝ) ≤ 16 * (Fintype.card G:ℝ) * w := by
    unfold j
    push_cast
    gcongr
    exact card_le_univ _
  exact (add_le_add arcs count).trans (le_of_eq (by ring))

/-- Lemma 14 with the specified ceiling logarithm, for all nonempty sets
of holes. The character bound is 50√(mw), and for m ≤ 2√n the overlap
bound is 8192w². -/
theorem distribution (ok : M.Valid x) (pos : 0 < M.holes.card) :
    Coupled x M (Nat.clog 2 (2 * Fintype.card G))
      (joint x (16 * M.holes.card * Nat.clog 2 (2 * Fintype.card G)) M) := by
  have np : 0 < Fintype.card G := Fintype.card_pos
  exact coupled ok pos (Nat.clog_pos (by decide) (by omega))
    (lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by decide : 1 < 2) (2 * Fintype.card G)))

end ModularGame.MixingJoint
