import ModularGame.TradePool

/-!
# Refreshing the dynamic pool

A pending index outside the protected pools replaces an assigned
light index of a new value. The held indices remain pending. The
number of holes stays constant, and the moment potential controls
the differences of the new pool throughout.
-/
open Finset
noncomputable section
namespace ModularGame.Many.Refresh
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M N : Matching I G} {x : I → G} {W Y : Finset I}
  {p m L u r c : ℕ}

def light (x : I → G) (u : ℕ) := univ.filter (fun i => freq univ x (x i) ≤ u)

structure Rich (x : I → G) (m L u : ℕ) : Prop where
  many : Fintype.card G ≤ 5*(light x u).card
  room : 10*(m+m*u) ≤ Fintype.card G
  cap : L^2*u ≤ 2*Fintype.card G
  positive : 0 < L

omit [DecidableEq I] [AddCommGroup G] [Fintype G] in
theorem light_count (x : I → G) (u : ℕ) (v : G) : freq (light x u) x v ≤ u := by
  by_cases h : v ∈ (light x u).image x
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (freq_mono (subset_univ _) _ _).trans (mem_filter.mp hi).2
  have empty : freq (light x u) x v = 0 := by
    rw [freq,card_eq_zero]
    exact eq_empty_of_forall_notMem (fun i hi => h (mem_image.mpr
      ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩))
  exact empty.le.trans (Nat.zero_le _)

theorem Rich.eligible (a : Rich x m L u) (ok : M.Valid x)
    (size : Fintype.card I = Fintype.card G) (holes : M.holes.card = m) (small : Y.card ≤ m) :
    ∃ A ⊆ M.used, Fintype.card G ≤ 10*A.card ∧
      (∀ v, freq A x v ≤ u) ∧ ∀ i ∈ A, x i ∉ Y.image x := by
  let D := light x u
  let V := Prune.hits D x (Y.image x)
  let A := (D ∩ M.used) \ V
  have inside : A ⊆ D ∩ M.used := sdiff_subset
  have bound : V.card ≤ m*u := by
    unfold V
    rw [Prune.hits_count]
    have h := sum_le_card_nsmul (Y.image x) (freq D x) _ (fun v _ => light_count x u v)
    rw [smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_image_le.trans small))
  have sub : D ⊆ A ∪ V ∪ M.pending := by
    intro i hi
    by_cases fresh : i ∈ M.used
    · apply mem_union_left
      by_cases seen : i ∈ V
      · exact mem_union_right _ seen
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,fresh⟩,seen⟩)
    exact mem_union_right _ (mem_pending.mpr fresh)
  have le := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [ok.pending_holes size,holes] at le
  refine ⟨A,inside.trans inter_subset_right,?_,?_,?_⟩
  · have mass : Fintype.card G ≤ 5*D.card := a.many
    linarith only [mass,le,bound,a.room]
  · exact fun v => (freq_mono (inside.trans inter_subset_left) x v).trans (light_count x u v)
  · exact fun i hi e => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_inter.mp (inside hi)).1,e⟩)

inductive Trades (x : I → G) : Matching I G → Matching I G → ℕ → Prop
  | nil (M : Matching I G) : Trades x M M 0
  | snoc {M P N : Matching I G} {i j : I} {h : G} {c d : ℕ}
      (past : Trades x M P c) (step : Trade.Exchange P N x i j h d) :
      Trades x M N (c+d)

variable [Nonempty I]

theorem draw (a : Rich x m L u) (ok : M.Valid x) (size : Fintype.card I = Fintype.card G)
    (holes : M.holes.card = m) (available : W.card + Y.card < m) (le : Y.card ≤ p)
    (good : Spread.Good (Y.image x) p (L^2) 40) :
    ∃ i j N h c, Trade.Exchange M N x i j h c ∧ N.Valid x ∧ i ∈ M.used ∧
      j ∉ M.used ∧ j ∉ W ∧ j ∉ Y ∧ N.used = insert j (M.used.erase i) ∧
      x i ∉ Y.image x ∧ Spread.Good ((insert i Y).image x) p (L^2) 40 ∧
        m*c ≤ 20*Fintype.card G := by
  have pending := (ok.pending_holes size).trans holes
  have no : ¬ M.pending ⊆ W ∪ Y := by
    intro sub
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨j,hj,out⟩ := not_subset.mp no
  obtain ⟨A,sub,many,low,avoid⟩ := a.eligible ok size holes (by omega : Y.card ≤ m)
  let f := pairing M x
  have pair : ∀ h, M.Pairing x h (f h) := pair_ok ok
  have positive : 0 < (cheap M x j A f).card := by
    have h := (Nat.mul_pos (by omega : 0 < M.holes.card) Fintype.card_pos).trans_le
      (supply ok pair sub many j)
    exact Nat.pos_of_mul_pos_left h
  have limit := cap ok pair sub many low a.cap j
  obtain ⟨e,he,new⟩ := good.draw limit (card_image_le.trans le)
    (pow_pos a.positive 2) positive (fun _ hp => avoid _ (hit ok sub hp).1)
  have fresh := mem_pending.mp hj
  obtain ⟨N,c,change,valid,used,cost⟩ := place ok pair sub fresh he
  have old := (hit ok sub he).1
  exact ⟨_,j,N,e.1,c,change,valid,sub old,fresh,fun h => out (mem_union_left _ h),
    fun h => out (mem_union_right _ h),used,avoid _ old,by rwa [image_insert],by rwa [← holes]⟩

end ModularGame.Many.Refresh
