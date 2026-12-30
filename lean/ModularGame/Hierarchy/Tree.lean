import ModularGame.Hierarchy.Merge

/-!
# A binary hierarchy on indexed trajectory steps

Each node releases a closed batch and passes a thin path to its
parent. Empty padding has no steps. Leaves and internal nodes use
the same list-of-blocks interface, with level zero at the leaves.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

abbrev Block := Finset ℕ

def segment (D l k : ℕ) := (Ico l (l+2^k)).filter (· < D)

theorem mem_segment {D l k i : ℕ} :
    i ∈ segment D l k ↔ (l ≤ i ∧ i < l+2^k) ∧ i < D := by
  simp [segment,and_assoc]

theorem leaf_segment (D l : ℕ) : segment D l 0 = if l < D then {l} else ∅ := by
  ext i
  rw [mem_segment,pow_zero]
  split
  · rw [mem_singleton]; omega
  · simp only [notMem_empty,iff_false]; omega

theorem segment_size (D l k : ℕ) : (segment D l k).card ≤ 2^k := by
  apply (card_filter_le _ _).trans
  simp

theorem segments_disjoint (D l k : ℕ) :
    Disjoint (segment D l k) (segment D (l+2^k) k) :=
  disjoint_left.mpr fun _ h h' =>
    (mem_segment.mp h).1.2.not_ge (mem_segment.mp h').1.1

theorem segments_union (D l k : ℕ) :
    segment D l k ∪ segment D (l+2^k) k = segment D l (k+1) := by
  ext i
  rw [mem_union,mem_segment,mem_segment,mem_segment,pow_succ]
  omega

theorem segment_root {D k : ℕ} (size : D ≤ 2^k) : segment D 0 k = range D := by
  ext i
  rw [mem_segment,mem_range]
  omega

def head {G : Type*} (p : ℕ → G) (i : ℕ) := p (i+1)

structure Tree where
  pass : Block
  row : ℕ → List Block

def tip (P R : Block) : Tree := ⟨P,fun i => if i=0 then [R] else []⟩

def branch (k : ℕ) (s t : Tree) (R : Block) : Tree :=
  ⟨(s.pass ∪ t.pass) \ R,fun i => if i=k+1 then [R] else s.row i ++ t.row i⟩

variable {G : Type*} [DecidableEq G] {p : ℕ → G} {D l k : ℕ} {t : Tree}

inductive Build (D : ℕ) (p : ℕ → G) : ℕ → ℕ → Tree → Prop
  | leaf (l : ℕ) (P R : Block) (partition : P ∪ R = segment D l 0)
      (apart : Disjoint P R) (path : Path p (head p) (p l) (p (l+1)) P)
      (batch : Closed p (head p) R) : Build D p l 0 (tip P R)
  | node {l k : ℕ} {s t : Tree} (first : Build D p l k s)
      (last : Build D p (l+2^k) k t) (R : Block) (sub : R ⊆ s.pass ∪ t.pass)
      (batch : Closed p (head p) R)
      (path : Path p (head p) (p l) (p (l+2^(k+1))) ((s.pass ∪ t.pass) \ R)) :
      Build D p l (k+1) (branch k s t R)

theorem Build.path (b : Build D p l k t) : Path p (head p) (p l) (p (l+2^k)) t.pass := by
  cases b with
  | leaf _ _ _ _ _ pass _ => rw [pow_zero]; exact pass
  | node _ _ _ _ _ pass => exact pass

theorem Build.sub (b : Build D p l k t) : t.pass ⊆ segment D l k := by
  induction b with
  | leaf _ _ _ partition _ _ _ => rw [← partition]; exact subset_union_left
  | node _ _ _ _ _ _ left right =>
    rw [← segments_union]
    exact sdiff_subset.trans (union_subset_union left right)

theorem Build.apart {s : Tree} (first : Build D p l k s)
    (last : Build D p (l+2^k) k t) : Disjoint s.pass t.pass :=
  (segments_disjoint D l k).mono first.sub last.sub

theorem leaf_exists (pad : ∀ i ≥ D, p (i+1) = p i) (l : ℕ) : ∃ t, Build D p l 0 t := by
  by_cases used : l < D
  · have one : segment D l 0 = {l} := by rw [leaf_segment,ite_eq_left used]
    by_cases loop : p l = p (l+1)
    · have stay : Path p (head p) (p l) (p (l+1)) ∅ := by
        rw [← loop]
        exact reflexive _ _ _
      exact ⟨_,.leaf l ∅ {l} (by simp [one]) (by simp) stay (Closed.single loop)⟩
    exact ⟨_,.leaf l {l} ∅ (by simp [one]) (by simp)
      (Path.single (u:=p) (v:=head p) (i:=l) loop) (closed_empty _ _)⟩
  have stay : Path p (head p) (p l) (p (l+1)) ∅ := by
    rw [pad l (not_lt.mp used)]
    exact reflexive _ _ _
  exact ⟨_,.leaf l ∅ ∅ (by simp [leaf_segment,used]) (by simp) stay (closed_empty _ _)⟩

variable [Fintype G]

theorem build (pad : ∀ i ≥ D, p (i+1) = p i) (l k : ℕ) : ∃ t, Build D p l k t := by
  induction k generalizing l with
  | zero => exact leaf_exists pad l
  | succ k ih =>
    obtain ⟨s,left⟩ := ih l
    obtain ⟨t,right⟩ := ih (l+2^k)
    obtain ⟨R,sub,batch,path⟩ := merge left.path right.path (left.apart right)
    rw [show l+2^k+2^k = l+2^(k+1) by rw [pow_succ]; omega] at path
    exact ⟨_,.node left right R sub batch path⟩

end ModularGame.Hierarchy
