import ModularGame.SparsePool
import ModularGame.TradeCost

/-!
# Sampling a returned light label

When at least n/10 indices are eligible, discard accepted draws
with path cost exceeding 20 n/m. At least one twentieth of the
original draws remain. The conditional label bound survives this
extra restriction, allowing the moment argument and work bound to
hold for the same sample.
-/
open Finset
noncomputable section
namespace ModularGame.Many.Refresh
open Matching Trade Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : Matching I G} {x : I → G} {A : Finset I} {j : I} {f : G → G → G}
  {p : G × G} {L u : ℕ}

def cheap (M : Matching I G) (x : I → G) (j : I) (A : Finset I) (f : G → G → G) :=
  (accepted M x j A f).filter (fun p =>
    M.holes.card * charge M x p ≤ 20*Fintype.card G)

theorem supply (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : A ⊆ M.used) (many : Fintype.card G ≤ 10*A.card) (j : I) :
    M.holes.card*Fintype.card G ≤ 20*(cheap M x j A f).card := by
  let V := accepted M x j A f
  let C := cheap M x j A f
  have inside : C ⊆ V := filter_subset _ _
  have bad (p : G × G) (hp : p ∈ V \ C) :
      20*Fintype.card G ≤ M.holes.card * charge M x p := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    exact le_of_not_ge (fun e => out (mem_filter.mpr ⟨mem,e⟩))
  have h := sum_le_sum bad
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  have le : ∑ p ∈ V \ C, charge M x p ≤ (Fintype.card G)^2 := by
    exact (sum_le_sum_of_subset sdiff_subset).trans
      ((Nat.le_add_left _ _).trans (total ok j A f))
  have cost := h.trans (Nat.mul_le_mul_left _ le)
  have excess : 20*(V \ C).card ≤ M.holes.card*Fintype.card G := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=G))
    linarith only [cost]
  have size := card_sdiff_add_card_eq_card inside
  rw [show V.card = _ from count ok pair sub j] at size
  change _ ≤ 20*C.card
  linarith only [Nat.mul_le_mul_left M.holes.card many,excess,size]

variable [Nonempty I]

def returned (M : Matching I G) (x : I → G) (j : I) (A : Finset I)
    (f : G → G → G) (p : G × G) :=
  Function.invFunOn (fun i => source M x i j) ↑A (f p.1 p.2)

omit [Fintype G] [DecidableEq G] in
theorem recover (ok : M.Valid x) (sub : A ⊆ M.used)
    {i : I} (hi : i ∈ A) (eq : source M x i j = f p.1 p.2) :
    returned M x j A f p = i := by
  have inj : Set.InjOn (fun i => source M x i j) (↑A : Set I) :=
    fun _ ha _ hb e => ok.right (sub ha) (sub hb) (sub_left_inj.mp e)
  unfold returned
  rw [← eq]
  exact inj.leftInvOn_invFunOn hi

theorem hit (ok : M.Valid x) (sub : A ⊆ M.used)
    (hp : p ∈ cheap M x j A f) :
    returned M x j A f p ∈ A ∧ source M x (returned M x j A f p) j = f p.1 p.2 := by
  obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hp).1).2
  rw [recover ok sub hi eq]
  exact ⟨hi,eq⟩

theorem cap (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : A ⊆ M.used) (many : Fintype.card G ≤ 10*A.card)
    (light : ∀ v, freq A x v ≤ u) (small : L^2*u ≤ 2*Fintype.card G)
    (j : I) (v : G) :
    L^2 * freq (cheap M x j A f) (fun p => x (returned M x j A f p)) v ≤
      40*(cheap M x j A f).card := by
  let D := A.filter (fun i => x i = v)
  have inside : D ⊆ M.used := (filter_subset _ _).trans sub
  have le : freq (cheap M x j A f) (fun p => x (returned M x j A f p)) v ≤
      (accepted M x j D f).card := by
    apply card_le_card
    intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    obtain ⟨old,src⟩ := hit ok sub mem
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp mem).1).1,
      mem_image.mpr ⟨_,mem_filter.mpr ⟨old,eq⟩,src⟩⟩
  rw [count ok pair inside] at le
  have limit := le.trans (Nat.mul_le_mul_left _ (light v))
  exact (Nat.mul_le_mul_left _ limit).trans (by
    linarith only [Nat.mul_le_mul_left M.holes.card small,supply ok pair sub many j])

variable [DecidableEq I]

theorem place (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : A ⊆ M.used) (hj : j ∉ M.used) (hp : p ∈ cheap M x j A f) :
    let i := returned M x j A f p
    ∃ N c, Exchange M N x i j p.1 c ∧ N.Valid x ∧
      N.used = insert j (M.used.erase i) ∧ M.holes.card*c ≤ 20*Fintype.card G := by
  obtain ⟨mem,bound⟩ := mem_filter.mp hp
  obtain ⟨old,eq⟩ := hit ok sub hp
  have hs := (mem_product.mp (mem_filter.mp mem).1).2
  obtain ⟨_,trace⟩ := pair p.1 p.2 hs
  have start : source M x (returned M x j A f p) j ∈ M.starts x p.1 := by
    rw [eq]
    exact mem_starts.mpr trace.stop
  have reach : M.Reaches x p.1 p.2 (source M x (returned M x j A f p) j) := by
    rw [eq]
    exact (pair p.1).reach hs
  obtain ⟨N,c,change,valid,used,le⟩ := exchange ok (sub old) hj (mem_holes.mp hs) start reach
  exact ⟨N,c,change,valid,used,(Nat.mul_le_mul_left _ le).trans bound⟩

end ModularGame.Many.Refresh
