import ModularGame.Hierarchy.Trajectory

/-!
# Assigned visits in the hierarchy

Each root can release its remaining path if it contains at least
the threshold number of visits. We bound the number of unassigned
visits and the number of blocks at each scale.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

def lookup (L : List Block) (j : ℕ) := L[j]?.getD ∅

theorem lookup_mem {L : List Block} {j : ℕ} (hj : j < L.length) :
    lookup L j ∈ L := by
  rw [lookup,List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

theorem lookup_sum (L : List Block) (f : Block → ℕ) :
    ∑ j ∈ range L.length, f (lookup L j) = total L f := by
  induction L with
  | nil => simp [total]
  | cons P L ih =>
    rw [List.length_cons,sum_range_succ']
    change (∑ j ∈ range L.length, f (lookup L j)) + f P = _
    rw [ih,add_comm]
    rfl

def emitted (t : Tree) (w : ℕ → ℕ) (k r i : ℕ) : List Block :=
  if i=k+1 then if r ≤ weight w t.pass then [t.pass] else [] else t.row i

def missed (t : Tree) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r ≤ weight w t.pass then 0 else weight w t.pass

theorem missed_bound (t : Tree) (w : ℕ → ℕ) (r : ℕ) : missed t w r ≤ r-1 := by
  unfold missed
  split <;> omega

variable {G : Type*} [DecidableEq G] {p : ℕ → G} {D k i r : ℕ} {t : Tree} {R : Block}
  {w : ℕ → ℕ}

theorem Build.release (b : Build D p 0 k t) (size : D ≤ 2^k) (r : ℕ) (w : ℕ → ℕ) :
    (∑ i ∈ range (k+2), total (emitted t w k r i) (weight w)) + missed t w r =
      weight w (range D) := by
  have line (i : ℕ) (hi : i ∈ range (k+1)) :
      total (emitted t w k r i) (weight w) = total (t.row i) (weight w) := by
    rw [emitted,ite_eq_right (mem_range.mp hi).ne]
  rw [sum_range_succ,sum_congr rfl line,← segment_root size,← b.account,add_assoc]
  simp only [emitted,ite_true,missed]
  split <;> simp [total]

theorem Build.length (b : Build D p 0 k t) (scale : 2^k ≤ 2*D)
    (level : i < k+2) :
    (emitted t w k r i).length * 2^i ≤ 4*D := by
  unfold emitted
  split
  next eq =>
    rw [eq,pow_succ]
    split <;> simp only [List.length_singleton,List.length_nil,one_mul,zero_mul] <;> omega
  rw [b.count (i:=i) (by omega)]
  omega

def Legal (p : ℕ → G) (D r : ℕ) (w : ℕ → ℕ) (P : Block) :=
  P ⊆ range D ∧ (Closed p (head p) P ∨ (r ≤ weight w P ∧
    ∃ a b, Path p (head p) a b P))

theorem Build.legal (b : Build D p 0 k t) (size : D ≤ 2^k)
    (level : i < k+2) (mem : R ∈ emitted t w k r i) :
    Legal p D r w R ∧ ∃ offset, R ⊆ segment D offset i := by
  unfold emitted at mem
  split at mem
  next eq =>
    split at mem
    next enough =>
      have same := List.mem_singleton.mp mem
      subst R
      have sub := b.sub
      rw [segment_root size] at sub
      refine ⟨⟨sub,Or.inr ⟨enough,_,_,b.path⟩⟩,0,?_⟩
      rw [segment_root (size.trans (Nat.pow_le_pow_right (by decide) (by omega)))]
      exact sub
    simp at mem
  obtain ⟨closed,sub,locality⟩ := b.locality (by omega) mem
  rw [segment_root size] at sub
  exact ⟨⟨sub,Or.inl closed⟩,locality⟩

abbrev Node (G : Type*) := Σ _ : G, ℕ

variable [Fintype G]

def nodes (row : G → List Block) : Finset (Node G) :=
  univ.sigma fun s => range (row s).length

def block (row : G → List Block) (j : Node G) := lookup (row j.1) j.2

omit [DecidableEq G] in
theorem block_mem {row : G → List Block} {j : Node G} (hj : j ∈ nodes row) :
    block row j ∈ row j.1 := lookup_mem (mem_range.mp (mem_sigma.mp hj).2)

def mass (row : G → List Block) (W : G → ℕ → ℕ) :=
  ∑ j ∈ nodes row, weight (W j.1) (block row j)

omit [DecidableEq G] in
theorem mass_eq (row : G → List Block) (W : G → ℕ → ℕ) :
    mass row W = ∑ s, total (row s) (weight (W s)) := by
  rw [mass,nodes,sum_sigma]
  exact sum_congr rfl fun s _ => lookup_sum (row s) (weight (W s))

variable [AddCommGroup G] {σ : Equiv.Perm G} {x : ℕ → G} {trees : G → Tree}
  {A : Finset G}

def rows (trees : G → Tree) (W : G → ℕ → ℕ) (k r i : ℕ) (s : G) :=
  emitted (trees s) (W s) k r i

theorem Forest.count (f : Forest σ x D k trees) (scale : 2^k ≤ 2*D)
    (level : i < k+2) (W : G → ℕ → ℕ) (r : ℕ) :
    (nodes (rows trees W k r i)).card * 2^i ≤ 4*Fintype.card G*D := by
  rw [nodes,card_sigma,sum_mul]
  have line (s : G) (_ : s ∈ univ) :
      (range (rows trees W k r i s).length).card * 2^i ≤ 4*D := by
    rw [card_range]
    exact (f s).length scale level
  apply (sum_le_sum line).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact le_of_eq (by ring)

def weights (σ : Equiv.Perm G) (x : ℕ → G) (D : ℕ) (A : Finset G) (s : G) :=
  visit A (trajectory σ x D s)

theorem Forest.distribution (f : Forest σ x D k trees) (size : D ≤ 2^k)
    (A : Finset G) (r : ℕ) :
    let W := weights σ x D A
    (∑ i ∈ range (k+2), mass (rows trees W k r i) W) +
    (∑ s, missed (trees s) (W s) r) = D*A.card := by
  intro W
  simp only [mass_eq]
  rw [sum_comm,← sum_add_distrib,← visit_total σ x D A]
  exact sum_congr rfl fun s _ => (f s).release size r (W s)

theorem Forest.common (f : Forest σ x D k trees) (size : D ≤ 2^k)
    (abundant : 2*Fintype.card G*(r-1) < D*A.card) :
    let W := weights σ x D A
    ∃ i < k+2, D*A.card ≤ 2*(k+2)*mass (rows trees W k r i) W := by
  intro W
  have absent : (∑ s, missed (trees s) (W s) r) ≤ Fintype.card G*(r-1) := by
    apply (sum_le_sum fun s _ => missed_bound (trees s) (W s) r).trans
    simp
  have all := f.distribution size A r
  change (∑ i ∈ range (k+2), mass (rows trees W k r i) W) +
    (∑ s, missed (trees s) (W s) r) = D*A.card at all
  obtain ⟨i,hi,top⟩ := exists_max_image (range (k+2))
    (fun j => mass (rows trees W k r j) W) (nonempty_range_iff.mpr (by omega))
  have hi' := sum_le_sum top
  rw [sum_const,card_range,smul_eq_mul] at hi'
  refine ⟨i,mem_range.mp hi,?_⟩
  rw [mul_assoc]
  rw [mul_assoc] at abundant
  omega

end ModularGame.Hierarchy
