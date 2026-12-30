import ModularGame.Refresh

/-!
# Dynamic pools from light occurrences

Refresh two disjoint pools in succession. The second sample uses
the already refreshed first pool as a protected set of indices.
Together they cost at most 10 n successful predecessor lookups.
-/
open Finset
noncomputable section
namespace ModularGame.Many.Refresh
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {M N P : Matching I G} {x : I → G} {W : Finset I}
  {p m L u r w c d : ℕ}

theorem run (a : Rich x m L u) (ok : M.Valid x) (size : Fintype.card I = Fintype.card G)
    (holes : M.holes.card = m) (protect : Disjoint M.used W) (space : W.card+p ≤ m)
    (le : r ≤ p) :
    ∃ (N : Matching I G) (Y : Finset I) (c : ℕ),
      Trades x M N c ∧ N.Valid x ∧ N.holes.card = m ∧ Disjoint N.used W ∧
      Disjoint W Y ∧ Disjoint N.used Y ∧ Set.InjOn x ↑Y ∧ Y.card = r ∧
      Spread.Good (Y.image x) p (L^2) 40 ∧ m*c ≤ r*(20*Fintype.card G) := by
  induction r with
  | zero =>
    exact ⟨M,∅,0,.nil _,ok,holes,protect,disjoint_empty_right _,disjoint_empty_right _,
      by simp,card_empty,by rw [image_empty]; exact Spread.initial _ _ _ _,by simp⟩
  | succ r ih =>
    obtain ⟨P,Y,c,old,valid,count,dis,apart,fresh,inj,eq,good,work⟩ := ih (by omega)
    obtain ⟨i,j,N,h,d,exchange,next,mem,unused,jw,jy,used,xi,more,cost⟩ :=
      draw a valid size count (by omega : W.card+Y.card < m) (by omega) good
    have iw : i ∉ W := disjoint_left.mp dis mem
    have iy : i ∉ Y := disjoint_left.mp fresh mem
    have ni : i ∉ N.used := by rw [used]; simp [show i ≠ j from fun e => unused (e ▸ mem)]
    have same : N.used.card = P.used.card := by
      rw [used,card_insert_of_notMem (fun hj => unused (mem_erase.mp hj).2)]
      exact card_erase_add_one mem
    refine ⟨N,insert i Y,c+d,.snoc old exchange,next,?_,?_,?_,?_,extend_inj inj xi,
      by rw [card_insert_of_notMem iy,eq],more,?_⟩
    · rw [next.card_holes,same,← valid.card_holes,count]
    · apply disjoint_left.mpr
      intro b hb hw
      rw [used] at hb
      rcases mem_insert.mp hb with rfl | old
      · exact jw hw
      · exact disjoint_left.mp dis (mem_erase.mp old).2 hw
    · exact disjoint_right.mpr fun b hb hw =>
        (mem_insert.mp hb).elim (fun e => iw (e ▸ hw)) (fun hy => disjoint_left.mp apart hw hy)
    · apply disjoint_left.mpr
      intro b hb hy
      rcases mem_insert.mp hy with rfl | prev
      · exact ni hb
      rw [used] at hb
      rcases mem_insert.mp hb with rfl | old
      · exact jy prev
      · exact disjoint_left.mp fresh (mem_erase.mp old).2 prev
    · rw [mul_add,add_mul,one_mul]
      exact Nat.add_le_add work cost

omit [Fintype I] [Nonempty I] [Fintype G] [DecidableEq G] in
theorem Trades.trans (first : Trades x M N c) (last : Trades x N P d) : Trades x M P (c+d) := by
  induction last with
  | nil => exact first
  | snoc _ step ih => rw [← add_assoc]; exact .snoc ih step

theorem pools (a : Rich x m L u) (ok : M.Valid x) (size : Fintype.card I = Fintype.card G)
    (holes : M.holes.card = m) (phase : Phase (Fintype.card G) L m w)
    (big : Fintype.card G < 2^w) :
    ∃ N A B c Δ, Trades x M N c ∧ N.Valid x ∧ N.holes.card = m ∧
      Pools N x A B ∧ Broad x A B (Fintype.card G) L m w Δ ∧ c ≤ 10*Fintype.card G := by
  let p := partners m
  have space : p+p ≤ m := by unfold p partners; omega
  obtain ⟨P,A,c,first,valid,count,_,_,fresh,ax,ac,_,work⟩ :=
    run a ok size holes (disjoint_empty_right _) (by rw [card_empty]; omega : (∅ : Finset I).card+p ≤ m)
      (le_refl p)
  obtain ⟨N,B,d,last,next,same,dis,apart,new,bx,bc,good,cost⟩ :=
    run a valid size count fresh (by rwa [ac] : A.card+p ≤ m) (le_refl p)
  have ea := (card_image_iff.mpr ax).trans ac
  have eb := (card_image_iff.mpr bx).trans bc
  have low : quota (Fintype.card G) m L ≤ L^2 := by
    have le : Fintype.card G ≤ 64*m*L * L^2 := by
      have h := Nat.mul_le_mul_right (L^3) phase.active.le
      linarith [phase.power]
    apply (ceilDiv_le_iff_le_mul (by have := phase.mp; have := phase.lp; positivity)).mpr
    exact le
  refine ⟨N,A,B,c+d,_,first.trans last,next,same,⟨apart,dis,new,ax,bx⟩,
    ⟨ea.ge,eb.ge,good.spread eb (pow_pos a.positive 2) big,?_⟩,?_⟩
  · rw [eb]
    exact Spread.fits phase.wp (by decide) (pow_pos a.positive 2) low
      (by rw [sq]; exact phase.wide le_rfl le_rfl) (by omega)
  · apply Nat.le_of_mul_le_mul_left _ phase.mp
    have cap : 4*p ≤ m := by unfold p partners; omega
    linarith only [work,cost,Nat.mul_le_mul_right (Fintype.card G) cap]

end ModularGame.Many.Refresh
