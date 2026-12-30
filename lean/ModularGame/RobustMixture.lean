import ModularGame.SmoothPools

/-!
# Generator smoothing with explicit pool hypotheses

An intact collection survives the deletion of at most T entries
from a total of at most 2w(T+1) entries. The pool difference cap
is stated at a scale d small enough to give a seed ball of size d/2.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Smooth

variable {G I : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {x : I → G} {E : Finset I} {V D : Finset G} {d Δ M w T : ℕ}

theorem pool_seed (vp : 4 ≤ V.card) (half : V.card ≤ 2*(V ∩ D).card)
    (sparse : Many.Sparse V Δ) (fit : 4*d*Δ ≤ V.card^2) :
    D.Nonempty ∧ d ≤ 2*(Flow.ball D 1).card := by
  let W := V ∩ D
  have large : 2 ≤ W.card := by unfold W; omega
  have sub : W ⊆ D := inter_subset_right
  have cnt := (card_le_card sub)
  have pairs := pool_pairs (D:=W) inter_subset_left sparse
  have balls := card_le_card (Flow.ball_mono sub 1)
  have up : W.card^2 ≤ 2 * ((Flow.ball D 1).card*Δ) := by
    linarith only [pairs,Nat.mul_le_mul_right Δ balls,Nat.mul_le_mul_right W.card large]
  have Δp : 0 < Δ := by
    have le : 0 < W.card^2 := pow_pos (by omega) _
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (le.trans_le up))
  refine ⟨card_pos.mp (by omega),?_⟩
  apply Nat.le_of_mul_le_mul_right _ Δp
  change V.card ≤ 2*W.card at half
  linarith only [fit,Nat.pow_le_pow_left half 2,up]

variable [DecidableEq I]

theorem mixture_robust (ep : 0 < E.card) (vp : 4 ≤ V.card)
    (sparse : Many.Sparse V Δ) (fit : 4*d*Δ ≤ V.card^2)
    (wp : 0 < w) (small : E.card ≤ 2*w*(T+1)) (lists : Few.Robust x E M T) :
    Robust (mixture x E V) d M w := by
  intro D miss
  obtain ⟨left,right⟩ := mixture_survives ep (by omega) miss
  have half : V.card ≤ 2*(V ∩ D).card := by
    have := card_sdiff_add_card_inter V D
    have h := Nat.mul_le_mul_right (V \ D).card (show 2 ≤ 8*w by omega)
    omega
  obtain ⟨ne,seed⟩ := pool_seed vp half sparse fit
  let C := E.filter (fun i => x i ∈ Dᶜ)
  have cost : C.card ≤ T := by
    have h : 8*w*C.card ≤ 2*w*(T+1) := left.trans small
    have e : 4*C.card ≤ T+1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*w by omega)
      linarith only [h]
    omega
  have sub : (E \ C).image x ⊆ D := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    exact by_contra fun h => out (mem_filter.mpr ⟨mem,mem_compl.mpr h⟩)
  exact ⟨ne,seed,(lists C (filter_subset _ _) cost).trans
    (card_le_card (Flow.reach_mono sub))⟩

theorem mixture_bound {u : G → ℝ} {R J : ℝ} (ep : 0 < E.card) (vp : 4 ≤ V.card)
    (sparse : Many.Sparse V Δ) (fit : 4*d*Δ ≤ V.card^2)
    (wp : 0 < w) (small : E.card ≤ 2*w*(T+1)) (lists : Few.Robust x E M T)
    (sub : Subprob u) (low : d * quad u ≤ R) (rp : 1 ≤ R)
    (dp : 0 < d) (lo : d ≤ M) (hi : M ≤ 2^w)
    (jp : 0 ≤ J) (large : (w:ℝ)^2*M^2 ≤ J*d^2) :
    form (control (jump (mixture x E V)) J) u ≤ 41474*R/(M:ℝ) :=
  generator (mixture_kernel _ ep (by omega)) (mixture_robust ep vp sparse fit wp small lists)
    sub low rp wp dp lo hi jp large

end ModularGame.Smooth
