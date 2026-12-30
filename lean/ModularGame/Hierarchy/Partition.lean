import ModularGame.Hierarchy.Tree

/-!
# Conservation and size of hierarchy levels

At each level there are at most 2^k / 2^i blocks. Every assigned
edge belongs to a segment of the corresponding length. The
conservation identity is simultaneous for every choice of weights,
including the indicator of any one step.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

def total (L : List Block) (f : Block → ℕ) := (L.map f).sum

@[simp] theorem total_append (L K : List Block) (f : Block → ℕ) :
    total (L ++ K) f = total L f + total K f := by simp [total]

@[simp] theorem total_single (P : Block) (f : Block → ℕ) : total [P] f = f P := by
  simp [total]

def weight (w : ℕ → ℕ) (P : Block) := ∑ i ∈ P, w i

theorem weight_union {P Q : Block} (dis : Disjoint P Q) (w : ℕ → ℕ) :
    weight w (P ∪ Q) = weight w P + weight w Q := sum_union dis

theorem weight_diff {P Q : Block} (sub : P ⊆ Q) (w : ℕ → ℕ) :
    weight w (Q \ P) + weight w P = weight w Q := sum_sdiff sub

variable {G : Type*} [DecidableEq G] {p : ℕ → G} {D l k i : ℕ} {t : Tree} {R : Block}

theorem Build.count (b : Build D p l k t) (level : i ≤ k) :
    (t.row i).length * 2^i = 2^k := by
  induction b with
  | leaf => simp [tip,show i = 0 by omega]
  | @node l k s t first last R _ _ _ left right =>
    by_cases atTop : i = k+1
    · simp [branch,atTop]
    simp only [branch,ite_eq_right atTop,List.length_append,add_mul]
    rw [left (by omega),right (by omega),pow_succ]
    omega

theorem Build.locality (b : Build D p l k t) (level : i ≤ k) (mem : R ∈ t.row i) :
    Closed p (head p) R ∧ R ⊆ segment D l k ∧
      ∃ offset, R ⊆ segment D offset i := by
  induction b with
  | @leaf l P T partition _ _ closed =>
    have zero : i=0 := by omega
    subst i
    have eq : R=T := by simpa [tip] using mem
    subst R
    have sub : T ⊆ segment D l 0 := by rw [← partition]; exact subset_union_right
    exact ⟨closed,sub,l,sub⟩
  | @node l k s t first last T sub closed _ left right =>
    by_cases atTop : i = k+1
    · subst i
      have eq : R=T := by simpa [branch] using mem
      subst R
      have inside : T ⊆ segment D l (k+1) := by
        rw [← segments_union]
        exact sub.trans (union_subset_union first.sub last.sub)
      exact ⟨closed,inside,l,inside⟩
    simp only [branch,ite_eq_right atTop,List.mem_append] at mem
    rw [← segments_union]
    rcases mem with h | h
    · obtain ⟨one,two,three⟩ := left (by omega) h
      exact ⟨one,two.trans subset_union_left,three⟩
    obtain ⟨one,two,three⟩ := right (by omega) h
    exact ⟨one,two.trans subset_union_right,three⟩

theorem Build.account (b : Build D p l k t) (w : ℕ → ℕ) :
    (∑ i ∈ range (k+1), total (t.row i) (weight w)) + weight w t.pass =
      weight w (segment D l k) := by
  induction b with
  | @leaf l P R partition dis _ _ =>
    rw [← partition,weight_union dis]
    simp [tip,add_comm]
  | @node l k s t first last R sub _ _ left right =>
    have line (i : ℕ) (hi : i ∈ range (k+1)) :
        total ((branch k s t R).row i) (weight w) =
        total (s.row i) (weight w) + total (t.row i) (weight w) := by
      simp only [branch,ite_eq_right (mem_range.mp hi).ne,total_append]
    rw [sum_range_succ,sum_congr rfl line,sum_add_distrib,← segments_union,
      weight_union (segments_disjoint D l k)]
    have kept := weight_diff sub w
    rw [weight_union (first.apart last)] at kept
    simp only [branch,ite_true,total_single]
    omega

end ModularGame.Hierarchy
