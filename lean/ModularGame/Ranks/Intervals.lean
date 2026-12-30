import ModularGame.Convolution.Ladder

/-!
# Breaking a rank order at a finite set of cuts

Two elements belong to the same part when comparisons of their
ranks with all the cuts give the same answers. Selecting any
collection of these parts costs at most one more interval than
there are cuts.
-/
open Finset
noncomputable section
namespace ModularGame.Ranks
open Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G] {h c : ℕ}
  {L : Ladder G h c} {T : Finset ℕ} {a b x y : ℕ}

def interval (L : Ladder G h c) (a b : ℕ) :=
  {u : G | a ≤ (L.rank u).val ∧ (L.rank u).val < b}

def Cut (T : Finset ℕ) (x y : ℕ) := ∀ t ∈ T, (x < t ↔ y < t)

def Constant (L : Ladder G h c) (T : Finset ℕ) (S : Set G) :=
  ∀ x y, Cut T (L.rank x).val (L.rank y).val → (x ∈ S ↔ y ∈ S)

def Pieces (L : Ladder G h c) (S : Set G) (k : ℕ) :=
  ∃ (R : Finset ℕ) (stop : ℕ → ℕ), R.card ≤ k ∧
    (∀ a ∈ R, a < stop a ∧ stop a ≤ Fintype.card G) ∧
    (∀ x, x ∈ S ↔ ∃ a ∈ R, x ∈ interval L a (stop a)) ∧
    (∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (interval L a (stop a)) (interval L b (stop b)))

def close (T : Finset ℕ) (n a : ℕ) :=
  (insert n (T.filter (a < ·))).min' (insert_nonempty _ _)

theorem close_le (T : Finset ℕ) (n a : ℕ) : close T n a ≤ n :=
  min'_le _ _ (mem_insert_self _ _)

theorem before_close {n : ℕ} (ht : b ∈ T) (lt : a < b) (h : x < close T n a) : x < b :=
  lt_of_lt_of_le h (min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨ht,lt⟩)))

theorem exists_part {n : ℕ} (hx : x < n) (T : Finset ℕ) :
    ∃ a ∈ insert 0 T, a ≤ x ∧ x < close (insert 0 T) n a := by
  let R := insert 0 T
  have pos : (R.filter (· ≤ x)).Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,Nat.zero_le _⟩⟩
  let a := (R.filter (· ≤ x)).max' pos
  obtain ⟨ha,ax⟩ := mem_filter.mp (max'_mem _ pos)
  refine ⟨a,ha,ax,?_⟩
  have all : ∀ b ∈ insert n (R.filter (a < ·)), x < b := by
    intro b hb
    rcases mem_insert.mp hb with rfl|sub
    · exact hx
    obtain ⟨ht,lt⟩ := mem_filter.mp sub
    exact lt_of_not_ge (fun bx => lt.not_ge (le_max' _ _ (mem_filter.mpr ⟨ht,bx⟩)))

  exact all _ (min'_mem _ _)

theorem fixed {n : ℕ} (hx : a ≤ x ∧ x < close (insert 0 T) n a)
    (hy : a ≤ y ∧ y < close (insert 0 T) n a) : Cut T x y := by
  intro t ht
  by_cases le : a < t
  · exact iff_of_true (before_close (mem_insert_of_mem ht) le hx.2)
      (before_close (mem_insert_of_mem ht) le hy.2)
  omega

theorem Constant.pieces {S : Set G} (h : Constant L T S) : Pieces L S (T.card+1) := by
  classical
  let A := insert 0 T
  let stop := close A (Fintype.card G)
  let R := A.filter (fun a => ∃ x ∈ S, x ∈ interval L a (stop a))
  refine ⟨R,stop,(card_filter_le _ _).trans (card_insert_le _ _),?_,?_,?_⟩
  · intro a ha
    obtain ⟨_,x,_,lo,hi⟩ := mem_filter.mp ha
    exact ⟨lo.trans_lt hi,close_le _ _ _⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,ha,part⟩ := exists_part (L.rank x).isLt T
      exact ⟨a,mem_filter.mpr ⟨ha,x,hx,part⟩,part⟩
    rintro ⟨a,ha,part⟩
    obtain ⟨_,y,hy,here⟩ := mem_filter.mp ha
    exact (h x y (fixed part here)).mpr hy
  intro a ha b hb ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (before_close (mem_filter.mp hb).1 lt hx.2).not_ge hy.1
  exact (before_close (mem_filter.mp ha).1 lt hy.2).not_ge hx.1

theorem Pieces.mono {S : Set G} (h : Pieces L S a) (le : a ≤ b) : Pieces L S b := by
  obtain ⟨R,stop,sz,more⟩ := h
  exact ⟨R,stop,sz.trans le,more⟩

end ModularGame.Ranks
