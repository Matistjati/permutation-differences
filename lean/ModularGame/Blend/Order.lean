import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.End

/-!
# An ordering along permutation cycles

The next element is the successor of the current one whenever it has
not been visited. Thus a forward step increases rank by at most one.
Every cut in this order crosses at most one edge in either direction.
-/
open Finset
noncomputable section
namespace ModularGame.Blend
variable {G : Type*} [DecidableEq G] [Fintype G]

structure Line (π : Equiv.Perm G) where
  index : G → ℕ
  inj : Function.Injective index
  bounded : ∀ i, index i < Fintype.card G
  next : ∀ i, index (π i) ≤ index i + 1

variable {π : Equiv.Perm G} {S : Finset G}

private theorem extend_order (π : Equiv.Perm G) (S : Finset G) (f : G → ℕ)
    (inj : Set.InjOn f ↑S) (bound : ∀ i ∈ S, f i < S.card)
    (next : ∀ i ∈ S, π i ∈ S → f (π i) ≤ f i + 1)
    (last : ∀ i ∈ S, π i ∉ S → f i+1 = S.card) : Nonempty (Line π) := by
  by_cases done : S = univ
  · subst S
    exact ⟨⟨f, fun i j e => inj (mem_univ i) (mem_univ j) e,
      fun i => by simpa using bound i (mem_univ _),
      fun i => next _ (mem_univ _) (mem_univ _)⟩⟩
  have pick : ∃ v ∉ S, ∀ i ∈ S, π i ∉ S → π i = v := by
    by_cases continuing : ∃ i ∈ S, π i ∉ S
    · obtain ⟨i, hi, free⟩ := continuing
      exact ⟨π i, free, fun j hj hj' => congrArg π (inj hj hi (Nat.succ.inj
        ((last j hj hj').trans (last i hi free).symm)))⟩
    · obtain ⟨v,hv⟩ := not_forall.mp (show ¬∀ i, i ∈ S by
        intro all
        exact done (eq_univ_of_forall all))
      exact ⟨v,hv,fun i hi hn => (continuing ⟨i,hi,hn⟩).elim⟩
  obtain ⟨v, free, outgoing⟩ := pick
  let g := Function.update f v S.card
  have gv : g v = S.card := Function.update_self _ _ _
  have old (i : G) (hi : i ∈ S) : g i = f i :=
    Function.update_of_ne (show i ≠ v from fun e => free (e ▸ hi)) _ _
  have cnt := card_insert_of_notMem free
  have bound' (i : G) (hi : i ∈ insert v S) : g i < (insert v S).card := by
    rw [cnt]
    rcases mem_insert.mp hi with rfl | hi
    · exact gv.le.trans_lt (Nat.lt_succ_self _)
    · rw [old i hi]
      exact Nat.lt_succ_of_lt (bound i hi)
  apply extend_order π (insert v S) g _ bound'
  · intro i hi hin
    rcases mem_insert.mp hi with rfl | hi
    · have h := bound' _ hin
      rw [cnt] at h
      omega
    · rw [old i hi]
      by_cases yes : π i ∈ S
      · rw [old _ yes]
        exact next i hi yes
      · rw [outgoing i hi yes, gv, last i hi yes]
  · intro i hi no
    rcases mem_insert.mp hi with rfl | hi
    · rw [gv, cnt]
    · have ne := outgoing i hi (fun e => no (mem_insert_of_mem e))
      exact (no (mem_insert.mpr (.inl ne))).elim
  · intro i hi j hj eq
    rcases mem_insert.mp hi with rfl | ia <;> rcases mem_insert.mp hj with rfl | jb
    · rfl
    · rw [gv, old _ jb] at eq
      exact ((bound _ jb).ne eq.symm).elim
    · rw [gv, old _ ia] at eq
      exact ((bound _ ia).ne eq).elim
    · rw [old _ ia, old _ jb] at eq
      exact inj ia jb eq
termination_by Fintype.card G - S.card
decreasing_by
  have := card_le_univ (insert v S)
  omega

theorem line_exists (π : Equiv.Perm G) : Nonempty (Line π) :=
  extend_order π ∅ (fun _ => 0) (by simp) (by simp) (by simp) (by simp)

def cut (π : Equiv.Perm G) (S : Finset G) := S.filter (fun u => π u ∉ S)

def after (π : Equiv.Perm G) (S : Finset G) := S.image π \ S

omit [Fintype G] in
theorem cut_after (π : Equiv.Perm G) (S : Finset G) :
    (cut π S).card = (after π S).card := by
  have eq : (cut π S).image π = after π S := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      obtain ⟨hs, no⟩ := mem_filter.mp hu
      exact mem_sdiff.mpr ⟨mem_image_of_mem π hs, no⟩
    · intro hz
      obtain ⟨ha, no⟩ := mem_sdiff.mp hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu,no⟩, rfl⟩
  rw [← eq, card_image_iff.mpr π.injective.injOn]

def Line.left (L : Line π) (m : ℕ) := univ.filter (fun i => L.index i < m)

theorem Line.cut_left (L : Line π) (m : ℕ) : (cut π (L.left m)).card ≤ 1 := by
  have one (i : G) (hi : i ∈ cut π (L.left m)) : L.index i+1 = m := by
    obtain ⟨hl, hr⟩ := mem_filter.mp hi
    have low := (mem_filter.mp hl).2
    have high : m ≤ L.index (π i) :=
      le_of_not_gt (fun e => hr (mem_filter.mpr ⟨mem_univ _,e⟩))
    have := L.next i
    omega
  apply card_le_one.mpr
  intro i hi j hj
  exact L.inj (Nat.succ.inj ((one i hi).trans (one j hj).symm))

theorem Line.back_left (L : Line π) (m : ℕ) :
    ((L.left m) \ (L.left m).image π).card ≤ 1 := by
  rw [card_sdiff_comm (show (L.left m).card = ((L.left m).image π).card from
    (card_image_iff.mpr π.injective.injOn).symm)]
  exact (cut_after π (L.left m)).ge.trans (L.cut_left m)

def Line.part (L : Line π) (w : ℕ) (i : G) := L.index i / w

def Line.chunk (L : Line π) (w j : ℕ) := univ.filter (fun i => L.part w i = j)

omit [DecidableEq G] in
theorem Line.chunk_mem (L : Line π) {w j : ℕ} {i : G} :
    i ∈ L.chunk w j ↔ L.part w i = j := by simp [chunk]

theorem Line.interval (L : Line π) {w : ℕ} (pw : 0 < w) (j : ℕ) :
    L.chunk w j = L.left ((j+1)*w) \ L.left (j*w) := by
  ext i
  rw [L.chunk_mem, mem_sdiff]
  simp only [left, mem_filter, mem_univ, true_and, ← Nat.div_lt_iff_lt_mul pw, part]
  omega

theorem Line.chunk_cut (L : Line π) {w : ℕ} (pw : 0 < w) (j : ℕ) :
    (cut π (L.chunk w j)).card ≤ 2 := by
  let A := L.left ((j+1)*w)
  let B := L.left (j*w)
  rw [L.interval pw j]
  have sub : after π (A \ B) ⊆ after π A ∪ (B \ B.image π) := by
    intro z hz
    obtain ⟨im, outside⟩ := mem_sdiff.mp hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp im
    obtain ⟨ia, ib⟩ := mem_sdiff.mp hi
    by_cases inA : π i ∈ A
    · have h : π i ∈ B := by by_contra hn; exact outside (mem_sdiff.mpr ⟨inA,hn⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨h, fun he => ib
        (by obtain ⟨a, ha, e⟩ := mem_image.mp he; rwa [← π.injective e])⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_image_of_mem π ia,inA⟩)
  rw [cut_after]
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [← cut_after]
  exact Nat.add_le_add (L.cut_left _) (L.back_left _)

end ModularGame.Blend
