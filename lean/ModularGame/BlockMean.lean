import ModularGame.BlockRun

/-!
# Expected work of sampling a block

Sample a remaining index and two different unused endpoints uniformly.
Both selected endpoints are discarded. Supplied good peaks give a
harmonic bound for the full adaptive process. Without a peak every
draw incurs at most n lookups.
-/
open Finset
noncomputable section
namespace ModularGame.Block
open Matching Few

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {x : I → G} {X Y : Finset I} {M : Matching I G}
  {H P : Finset G} {w r fee : ℕ}

def Options (Y : Finset I) (P : Finset G) := Y ×ˢ P.offDiag

structure Available (x : I → G) (X Y : Finset I) (H P : Finset G) (M : Matching I G) : Prop where
  ok : M.Valid x
  small : Y ⊆ X
  sub : P ⊆ H
  free : P ⊆ M.holes
  balance : P.card + 2*X.card = H.card + 2*Y.card
  fresh : Disjoint M.used Y

theorem Available.many (a : Available x X Y H P M)
    (few : 4*X.card ≤ H.card) : H.card ≤ 2*P.card := by
  have := a.balance
  omega

theorem Available.supply (a : Available x X Y H P M) (large : 4 ≤ H.card)
    (few : 4*X.card ≤ H.card) (pos : 0 < Y.card) : 0 < ((Options Y P).card:ℝ) := by
  have h := pairs large (a.many few)
  have hp := pow_pos (by omega : 0 < H.card) 2
  exact Nat.cast_pos.mpr (by rw [Options,card_product]; exact Nat.mul_pos pos (by omega))

theorem Available.immediate (a : Available x X Y H P M)
    (estimate : Good x X H (Fintype.card G) H.card w r ∨ fee = Fintype.card G)
    (large : 4 ≤ H.card) (few : 4*X.card ≤ H.card) :
    ∑ p ∈ Options Y P, M.toll x p.1 p.2 ≤
      P.offDiag.card * (512*Fintype.card G*w*r) + (Options Y P).card * fee := by
  rcases estimate with peak | e
  · have total := toll_sum a.ok a.small a.sub a.free peak
    have le := Nat.mul_le_mul_right (64*w*r*Fintype.card G) (pairs large (a.many few))
    exact total.trans ((show 64*w*r*H.card^2*Fintype.card G ≤
      P.offDiag.card * (512*Fintype.card G*w*r) by linarith).trans (Nat.le_add_right _ _))
  · have le := sum_le_card_nsmul (Options Y P) (fun p => M.toll x p.1 p.2)
      (Fintype.card G) (fun _ _ => toll_le.trans a.ok.card_used_le)
    rw [smul_eq_mul] at le
    rw [e]
    exact le.trans (Nat.le_add_left _ _)

variable [DecidableEq I]

def discard (P : Finset G) (p : G × G) := (P.erase p.1).erase p.2

theorem Available.child (a : Available x X Y H P M) {p : I × G × G} (hp : p ∈ Options Y P) :
    Exec x M (M.draw x p.1 p.2) (M.toll x p.1 p.2) ∧
    Available x X (Y.erase p.1) H (discard P p.2) (M.draw x p.1 p.2) := by
  obtain ⟨yi,pair⟩ := mem_product.mp hp
  obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp pair
  have unused : p.1 ∉ M.used := fun h => disjoint_left.mp a.fresh h yi
  have paths : p.2 ∈ M.holes.offDiag := mem_offDiag.mpr ⟨a.free hs,a.free ht,ne⟩
  have run := draw_exec a.ok unused paths
  refine ⟨run,run.valid a.ok,(erase_subset _ _).trans a.small,
    (erase_subset _ _).trans ((erase_subset _ _).trans a.sub),?_,?_,?_⟩
  · intro v hv
    obtain ⟨nt,old⟩ := mem_erase.mp hv
    obtain ⟨ns,mem⟩ := mem_erase.mp old
    exact mem_holes.mpr
      (extend_free a.ok (mem_holes.mp (a.free hs)) (mem_holes.mp (a.free mem)) ns nt)
  · have e : p.2.2 ∈ P.erase p.2.1 := mem_erase.mpr ⟨ne.symm,ht⟩
    have b := card_erase_add_one hs
    have c := card_erase_add_one e
    have d := card_erase_add_one yi
    have f := a.balance
    unfold discard
    omega
  · apply disjoint_left.mpr
    intro j hj hit
    obtain ⟨neq,mem⟩ := mem_erase.mp hit
    rcases mem_insert.mp hj with eq | used
    · exact neq eq
    · exact disjoint_left.mp a.fresh used mem

def draws (x : I → G) : ℕ → Matching I G → Finset I → Finset G → ℝ
  | 0, _, _, _ => 0
  | k+1, M, Y, P => (∑ p ∈ Options Y P, ((M.toll x p.1 p.2:ℝ) +
      draws x k (M.draw x p.1 p.2) (Y.erase p.1) (discard P p.2))) / (Options Y P).card

end ModularGame.Block
