import ModularGame.Hierarchy.Trajectory

/-!
# A consistent choice of local hierarchy

The same merge can be used whenever the passed arcs and their
endpoint data agree. This gives a hierarchy on every walk that
can be recomputed on any subtree from that subtree alone.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

open scoped Classical in
def pick (ok : Block → Prop) : Block :=
  if h : ∃ R, ok R then Classical.choose h else ∅

theorem pick_spec {ok : Block → Prop} (possible : ∃ R, ok R) : ok (pick ok) := by
  rw [pick,dite_eq_left possible]
  exact Classical.choose_spec possible

variable {G : Type*} [DecidableEq G] {D l k : ℕ} {p q : ℕ → G}
  {F : Block} {a b : G}

def Release (p : ℕ → G) (a b : G) (F R : Block) :=
  R ⊆ F ∧ Closed p (head p) R ∧ Path p (head p) a b (F \ R)

theorem freq_congr (eq : ∀ i ∈ F, p i = q i) (x : G) :
    freq F p x = freq F q x := by
  unfold freq
  exact congrArg Finset.card (filter_congr fun i hi => by rw [eq i hi])

theorem release_congr (left : ∀ i ∈ F, p i = q i) (right : ∀ i ∈ F, head p i = head q i)
    (a b : G) : Release p a b F = Release q a b F := by
  funext R
  apply propext
  by_cases sub : R ⊆ F
  · have one (x : G) := freq_congr (fun i hi => left i (sub hi)) x
    have two (x : G) := freq_congr (fun i hi => right i (sub hi)) x
    have three (x : G) := freq_congr (F:=F \ R) (fun i hi => left i (mem_sdiff.mp hi).1) x
    have four (x : G) := freq_congr (F:=F \ R) (fun i hi => right i (mem_sdiff.mp hi).1) x
    simp only [Release,Closed,Degree,one,two]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · intro w
      exact ⟨fun x => by rw [← three,← four]; exact w.balance x,
        fun x => by rw [← three]; exact w.cap x⟩
    intro w
    exact ⟨fun x => by rw [three,four]; exact w.balance x,
      fun x => by rw [three]; exact w.cap x⟩
  simp [Release,sub]

def canonical (D : ℕ) (p : ℕ → G) (l : ℕ) : ℕ → Tree
  | 0 => if l < D then if p l = p (l+1) then tip ∅ {l} else tip {l} ∅ else tip ∅ ∅
  | k+1 =>
    let s := canonical D p l k
    let t := canonical D p (l+2^k) k
    branch k s t (pick (Release p (p l) (p (l+2^(k+1))) (s.pass ∪ t.pass)))

variable [Fintype G]

theorem canonical_build (pad : ∀ i ≥ D, p (i+1) = p i) (l k : ℕ) :
    Build D p l k (canonical D p l k) := by
  induction k generalizing l with
  | zero =>
    rw [canonical]
    split
    next used =>
      split
      next eq =>
        have stay : Path p (head p) (p l) (p (l+1)) ∅ := by
          rw [← eq]
          exact reflexive _ _ _
        exact .leaf l ∅ {l} (by simp [leaf_segment,used]) (by simp) stay (Closed.single eq)
      next ne =>
        exact .leaf l {l} ∅ (by simp [leaf_segment,used]) (by simp)
          (Path.single (u:=p) (v:=head p) (i:=l) ne) (closed_empty _ _)
    next unused =>
      have stay : Path p (head p) (p l) (p (l+1)) ∅ := by
        rw [pad l (not_lt.mp unused)]
        exact reflexive _ _ _
      exact .leaf l ∅ ∅ (by simp [leaf_segment,unused]) (by simp) stay (closed_empty _ _)
  | succ k ih =>
    have first := ih l
    have last := ih (l+2^k)
    have possible := merge first.path last.path (first.apart last)
    rw [show l+2^k+2^k = l+2^(k+1) by rw [pow_succ]; omega] at possible
    have spec := pick_spec (ok:=Release p (p l) (p (l+2^(k+1)))
      ((canonical D p l k).pass ∪ (canonical D p (l+2^k) k).pass)) possible
    rw [canonical]
    exact .node first last _ spec.1 spec.2.1 spec.2.2

theorem canonical_eq (pad : ∀ i ≥ D, p (i+1) = p i)
    (agree : ∀ i, l ≤ i → i ≤ l+2^k → p i = q i) :
    canonical D p l k = canonical D q l k := by
  induction k generalizing l with
  | zero =>
    have one := agree l le_rfl (Nat.le_add_right _ _)
    have two := agree (l+1) (by omega) (by simp)
    rw [canonical,canonical,one,two]
  | succ k ih =>
    have width : l+2^(k+1) = l+2^k+2^k := by rw [pow_succ]; omega
    have first := ih (l:=l) (fun i lo hi => agree i lo (by omega))
    have last := ih (l:=l+2^k) (fun i lo hi => agree i (by omega) (by omega))
    let F := (canonical D p l k).pass ∪ (canonical D p (l+2^k) k).pass
    have sub : F ⊆ segment D l (k+1) := by
      rw [← segments_union]
      exact union_subset_union (canonical_build pad l k).sub (canonical_build pad _ k).sub
    have both (i : ℕ) (hi : i ∈ F) : l ≤ i ∧ i < l+2^(k+1) := (mem_segment.mp (sub hi)).1
    have release := release_congr (p:=p) (q:=q) (F:=F)
      (fun i hi => agree i (both i hi).1 (both i hi).2.le)
      (fun i hi => agree (i+1) (by have := both i hi; omega) (both i hi).2)
      (p l) (p (l+2^(k+1)))
    unfold F at release
    simp only [canonical,← first,← last,release,← agree l le_rfl (Nat.le_add_right _ _),
      ← agree _ (Nat.le_add_right _ _) le_rfl]

end ModularGame.Hierarchy
