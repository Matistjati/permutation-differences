import ModularGame.Hierarchy.Assignment

/-!
# Sampling by a uniform time and active vertex

The proof identifies the induced packet multiplicity exactly
for every outcome. The full draw is then a product of the time,
the active vertex, and the independent inspection ticket.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy.Plan

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {D r : ℕ} {M : State G} {g : G → ℕ} {p : Plan M g D r}

theorem Valid.locality (v : p.Valid) {a : Packet G} (ha : a ∈ p.packets) :
    p.batch a ⊆ range D ∧ ∃ offset, p.batch a ⊆ segment D offset a.1 := by
  obtain ⟨hl,hj⟩ := mem_sigma.mp ha
  have good := (v.forest a.2.1).legal v.size (mem_range.mp hl) (block_mem hj)
  exact ⟨good.1.1,good.2⟩

theorem Valid.residue_sub (v : p.Valid) (s : G) : residue (p.trees s) (p.W s) r ⊆ range D := by
  have inside := (v.forest s).sub
  rw [segment_root v.size] at inside
  unfold residue
  split
  · exact empty_subset _
  exact inside

theorem Valid.start_count (v : p.Valid) {a : Option (Packet G)} (ha : a ∈ p.pile) :
    (∑ s, ∑ i ∈ range D, if p.owner s i = a then p.W s i else 0) = p.mult a := by
  have step (s : G) (i : ℕ) (hi : i ∈ range D) :
      (if p.owner s i = a then p.W s i else 0) =
      (if p.owns s i a then p.W s i else 0) := by
    simp only [v.owner_iff s (mem_range.mp hi) ha]
  rw [sum_congr rfl (fun s _ => sum_congr rfl (step s))]
  cases a with
  | none =>
    apply sum_congr rfl
    intro s _
    have eq : (range D).filter (fun i => p.owns s i none) = residue (p.trees s) (p.W s) r := by
      ext i
      rw [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨v.residue_sub s h,h⟩⟩
    rw [← sum_filter,eq]
    exact residue_weight _ _ _
  | some a =>
    have inside : a ∈ p.packets := by simpa [pile] using ha
    rw [sum_eq_single a.2.1]
    · have eq : (range D).filter (fun i => p.owns a.2.1 i (some a)) = p.batch a := by
        ext i
        rw [mem_filter,owns]
        exact ⟨fun h => h.2.2,fun h => ⟨(v.locality inside).1 h,rfl,h⟩⟩
      rw [← sum_filter,eq]
      rfl
    · intro s _ ne
      simp [owns,Ne.symm ne]
    simp

def sample (p : Plan M g D r) (i : ℕ) (v : G) :=
  p.owner (origin M.σ p.x D i v) i

theorem heads_count (p : Plan M g D r) (i : ℕ) (a : Option (Packet G)) :
    (∑ s, if p.owner s i = a then p.W s i else 0) =
      ∑ v ∈ M.active g r, if p.sample i v = a then 1 else 0 := by
  rw [← Equiv.sum_comp (advance M.σ p.x D (i+1)).symm]
  have line (v : G) (_ : v ∈ univ) :
      (if p.owner ((advance M.σ p.x D (i+1)).symm v) i = a then
        p.W ((advance M.σ p.x D (i+1)).symm v) i else 0) =
      (if v ∈ M.active g r then if p.sample i v = a then 1 else 0 else 0) := by
    change (if p.sample i v = a then visit (M.active g r)
      (trajectory M.σ p.x D (origin M.σ p.x D i v)) i else 0) = _
    rw [visit,recover]
    split_ifs <;> rfl
  rw [sum_congr rfl line,← sum_filter,show univ.filter (fun v => v ∈ M.active g r) =
    M.active g r by ext; simp]

theorem Valid.sample_count (v : p.Valid) {a : Option (Packet G)} (ha : a ∈ p.pile) :
    (∑ i ∈ range D, ∑ u ∈ M.active g r, if p.sample i u = a then 1 else 0) = p.mult a := by
  rw [← v.start_count ha,sum_comm (s:=univ)]
  exact sum_congr rfl (fun i _ => (p.heads_count i a).symm)

theorem Valid.uniform (v : p.Valid) (L : ℕ) (f : Coin G → ℕ) :
    (∑ t ∈ range (tickets (M.error g) p.k), ∑ i ∈ range D, ∑ u ∈ M.active g r,
      f (t,p.sample i u)) = (p.draw L).sum f := by
  simp only [Draw.sum,draw,sum_product]
  apply sum_congr rfl
  intro t _
  have elem (a : Option (Packet G)) (ha : a ∈ p.pile) :
      p.mult a * f (t,a) =
      ∑ i ∈ range D, ∑ u ∈ M.active g r, if p.sample i u = a then f (t,a) else 0 := by
    rw [← v.sample_count ha]
    simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_congr rfl elem,sum_comm (s:=p.pile)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have inside : p.sample i u ∈ p.pile := (v.owner_mem _ (mem_range.mp hi)).1
  simp [inside]

end ModularGame.Hierarchy.Plan
