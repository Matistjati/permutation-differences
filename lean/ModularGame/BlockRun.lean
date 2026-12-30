import ModularGame.BlockCost

/-!
# Inserting a whole block

The fixed peak estimate holds throughout because the chosen endpoints
are deleted from the pool of available holes. A harmonic charge pays
for all the successful lookups, including late steps when only a few
candidate labels remain.
-/
open Finset
noncomputable section
namespace ModularGame.Block
open Matching Mixing Few

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {x : I → G} {X : Finset I} {M N : Matching I G}
  {H : Finset G} {B w r : ℕ}

theorem prepare (ok : M.Valid x) (pos : 0 < M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (cap : ∀ v, freq X x v ≤ B)
    (bp : 0 < B) (rp : 0 < r) (size : X.card ≤ M.holes.card)
    (bound : B*Fintype.card G ≤ r*M.holes.card^2) :
    ∃ (N : Matching I G) (z : ℕ), Flips x M (steps M.holes.card w) N z ∧
      Good x X N.holes (Fintype.card G) M.holes.card w r ∧
      z ≤ 64*Fintype.card G*w := by
  by_contra! h
  have wp : 0 < w := by omega
  let C : ℝ := 64*Fintype.card G*w
  have cp : 0 < C := by unfold C; positivity
  have dom (N : Matching I G) (z : ℕ) (run : Flips x M (steps M.holes.card w) N z) :
      C ≤ z + C * failure x X M.holes.card w r N := by
    unfold failure
    split
    next good =>
      rw [mul_zero,add_zero]
      unfold C
      exact_mod_cast (h N z run good).le
    next => rw [mul_one]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have a := average ok pos _ C C dom
  have b := mul_le_mul_of_nonneg_left (peak_tail ok pos big wl cap bp rp size bound) cp.le
  unfold C at a b cp
  linarith only [a,b,cp,flip_work ok pos w]

variable [DecidableEq I]

theorem insert_all {Y : Finset I} {P : Finset G} {M : Matching I G}
    (ok : M.Valid x) (small : Y ⊆ X) (sub : P ⊆ H)
    (free : P ⊆ M.holes) (peak : Good x X H (Fintype.card G) H.card w r)
    (large : 4 ≤ H.card) (few : 4*X.card ≤ H.card)
    (balance : P.card + 2*X.card = H.card + 2*Y.card) (fresh : Disjoint M.used Y) :
    ∃ N c, Exec x M N c ∧ N.used = M.used ∪ Y ∧
      (c:ℝ) ≤ credit (512*Fintype.card G*w*r) Y.card := by
  by_cases empty : Y = ∅
  · exact ⟨M,0,.nil M,by simp [empty],by simp [empty,credit]⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨i,hi,⟨s,t⟩,hp,work⟩ :=
    cheap ok small sub free peak large (by omega) pos
  obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp hp
  change s ∈ P at hs
  change t ∈ P at ht
  change s ≠ t at ne
  have unused : i ∉ M.used := fun h => disjoint_left.mp fresh h hi
  let Q := M.draw x i (s,t)
  let V := (P.erase s).erase t
  have pair : (s,t) ∈ M.holes.offDiag := mem_offDiag.mpr ⟨free hs,free ht,ne⟩
  have run := draw_exec ok unused pair
  have safe : V ⊆ Q.holes := by
    intro v hv
    obtain ⟨nt,old⟩ := mem_erase.mp hv
    obtain ⟨ns,mem⟩ := mem_erase.mp old
    exact mem_holes.mpr (extend_free ok (mem_holes.mp (free hs)) (mem_holes.mp (free mem)) ns nt)
  have same : V.card + 2*X.card = H.card + 2*(Y.erase i).card := by
    have e : t ∈ P.erase s := mem_erase.mpr ⟨ne.symm,ht⟩
    have a := card_erase_add_one hs
    have b := card_erase_add_one e
    have c := card_erase_add_one hi
    unfold V
    omega
  have keep : Disjoint Q.used (Y.erase i) := by
    apply disjoint_left.mpr
    intro j hj hit
    obtain ⟨neq,mem⟩ := mem_erase.mp hit
    rcases mem_insert.mp hj with eq | used
    · exact neq eq
    · exact disjoint_left.mp fresh used mem
  obtain ⟨N,c,rest,used,cost⟩ := insert_all (run.valid ok) (erase_subset _ _ |>.trans small)
    ((erase_subset _ _).trans ((erase_subset _ _).trans sub)) safe peak large few same keep
  refine ⟨N,_,run.trans rest,?_,?_⟩
  · rw [used,draw,extend_used,insert_union,← union_insert,insert_erase hi]
  · have h := pay (a:=512*Fintype.card G*w*r) pos (card_erase_add_one hi)
      (by rw [mul_one]; exact work :
        M.toll x i (s,t) * Y.card ≤ 512*Fintype.card G*w*r*1)
    rw [Nat.cast_add]
    exact (add_le_add le_rfl cost).trans h
termination_by Y.card
decreasing_by exact card_erase_lt_of_mem hi

def Run (x : I → G) (X : Finset I) (w r : ℕ) (M N : Matching I G) (z : ℕ) :=
  ∃ K c d, Flips x M (steps M.holes.card w) K c ∧
    Good x X K.holes (Fintype.card G) M.holes.card w r ∧ Exec x K N d ∧
    z = c+d

theorem run (ok : M.Valid x) (large : 4 ≤ M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (cap : ∀ v, freq X x v ≤ B)
    (bp : 0 < B) (rp : 0 < r) (few : 4*X.card ≤ M.holes.card)
    (bound : B*Fintype.card G ≤ r*M.holes.card^2) (fresh : Disjoint M.used X) :
    ∃ N z, Run x X w r M N z ∧ N.Valid x ∧ N.used = M.used ∪ X ∧
      z ≤ 64*Fintype.card G*w + 2*(512*Fintype.card G*w*r)*w := by
  obtain ⟨K,c,flips,good,work⟩ := prepare ok (by omega) big wl cap bp rp (by omega) bound
  obtain ⟨valid,keep⟩ := flips.valid ok
  have eq : K.holes.card = M.holes.card := by rw [valid.card_holes,keep,ok.card_holes]
  have wide := (card_le_univ M.holes).trans big.le
  have few' : X.card ≤ 2^w := by omega
  have peak := good
  rw [← eq] at peak
  obtain ⟨N,d,exec,used,cost⟩ := insert_all valid (Y:=X) Subset.rfl Subset.rfl
    Subset.rfl peak (by omega) (by omega) rfl (by rwa [keep])
  have le := cost.trans (credit_bound (by omega : 0 < w) few' _)
  exact ⟨N,c+d,⟨K,c,d,flips,good,exec,rfl⟩,exec.valid valid,by rwa [keep] at used,
    Nat.add_le_add work (by exact_mod_cast le)⟩

end ModularGame.Block
