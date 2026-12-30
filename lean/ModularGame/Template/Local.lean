import ModularGame.Template.Paths

/-!
# Immediate changes and the remaining core paths

We use the existing redirect operation and keep every step whose
head is occupied. Consequently free intermediate positions cause
no difficulty. A local change with no new hole preserves the
entire set of unused destinations, as required for another trial.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M N : State G} {D r : ℕ} {x : I → ℕ → G} {g : G → ℕ}
  {B : Finset G} {a : Core I G}

def unused (M : State G) := (M.S.image M.σ)ᶜ

omit [AddCommGroup G] in
theorem unused_card (M : State G) : (unused M).card = M.holes := by
  rw [unused,card_compl,card_image_of_injective _ M.σ.injective]
  rfl

omit [AddCommGroup G] in
theorem unchanged {p : ℕ → G} {Q : Block} {T : Finset G}
    (op : Redirect M N p Q T) (oldHeads : Q.image (head p) ⊆ M.S) (eq : N.S.card = M.S.card) :
    unused N = unused M := by
  have sub : N.S.image N.σ ⊆ M.S.image M.σ := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [op.domain] at hu
    rcases mem_union.mp hu with old|new
    · rw [op.rest u (disjoint_left.mp op.away old)]
      exact mem_image_of_mem _ (mem_sdiff.mp old).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp new
    rw [op.fresh i hi]
    exact mem_image_of_mem _ (oldHeads (mem_image_of_mem _ hi))
  have same := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ M.σ.injective,card_image_of_injective _ N.σ.injective,eq])
  rw [unused,unused,same]

structure Local (M N : State G) (g : G → ℕ) (r : ℕ) (p : ℕ → G) (Q : Block) : Prop where
  operation : Operation M N p Q
  step : ∃ w, 0 < w ∧ Improves M N g r w
  preserve : N.S.card = M.S.card → unused N = unused M

def Immediate (M : State G) (g : G → ℕ) (x : I → ℕ → G) (D r : ℕ) (a : Core I G) :=
  ∃ (Q : Block) (N : State G), Q ⊆ range D ∧ Local M N g r (path M.σ x D a) Q

def Remains (M : State G) (B : Finset G) (x : I → ℕ → G) (D r : ℕ) (a : Core I G) :=
  let p := path M.σ x D a
  a.2 ∈ M.S ∧ visits M.σ x D B a < r ∧
  ∃ Q ⊆ range D, (∃ b, Path p (head p) a.2 b Q) ∧ weight (visit B p) Q = visits M.σ x D B a

theorem immediate {Q : Block} (supply : Deficit M g (x a.1) D)
    (active : B ⊆ M.active g r) (sub : Q ⊆ range D)
    (marked : 0 < weight (visit B (path M.σ x D a)) Q)
    (permitted :
      let p := path M.σ x D a
      Closed p (head p) Q ∨
      ((a.2 ∉ M.S ∨ r ≤ weight (visit B p) Q) ∧ ∃ b, Path p (head p) a.2 b Q)) :
    Immediate M g x D r a := by
  let p := path M.σ x D a
  let J := keep M p Q
  let T := remove M p J
  obtain ⟨left,right⟩ : Set.InjOn p ↑Q ∧ Set.InjOn (head p) ↑Q := by
    rcases permitted with c | ⟨_,_,u⟩
    · exact ⟨c.left,c.right⟩
    exact ⟨u.left,u.right⟩
  obtain ⟨N,op⟩ := redirect M left right
  have included := (keep_sub M p Q).trans sub
  have fall : Fall M N g T := by
    intro d
    rw [op.count (x:=x a.1) (fun i hi =>
      traversal M.σ (x a.1) a.2 (mem_range.mp (included hi))) d]
    exact Nat.add_le_add_left ((card_le_card (filter_subset_filter _ included)).trans
      (supply d)) _
  have amount := (target_count (active.trans (filter_subset _ _)) right).trans
    (card_le_card (inter_subset_inter (Subset.refl T) active))
  have size : N.S.card + T.card = M.S.card + J.card := op.size
  have low : J.card ≤ T.card := by
    rw [← card_image_of_injOn op.right]
    exact card_le_card subset_union_left
  refine ⟨Q,N,sub,⟨op⟩,⟨_,marked,fall.improves op.inside amount (by omega) ?_⟩,
    unchanged op (image_subset_iff.mpr (fun _ hi => (mem_filter.mp hi).2))⟩
  intro lt
  rcases permitted with closed | ⟨rule,b,pth⟩
  · have eq : T.card = J.card := by
      rw [show T = J.image (head p) from remove_closed M closed,
        card_image_of_injOn op.right]
    omega
  have high : T.card ≤ J.card + 1 := by
    apply (card_le_card (remove_path M pth)).trans
    rw [← card_image_of_injOn op.right]
    exact card_insert_le _ _
  rcases rule with free | rich
  · have le : T.card ≤ J.card := by
      rw [← card_image_of_injOn op.right]
      apply card_le_card
      intro v hv
      rcases mem_insert.mp (remove_path M pth hv) with start|internal
      · exact (free (start ▸ op.inside hv)).elim
      exact internal
    omega
  exact ⟨by omega,rich⟩

theorem classify (supply : Deficit M g (x a.1) D)
    (active : B ⊆ M.active g r) (positive : 0 < visits M.σ x D B a) :
    Immediate M g x D r a ∨ Remains M B x D r a := by
  rcases split_walk M.σ x D B a with ⟨Q,sub,closed,hit⟩|⟨Q,sub,openPath,weight_eq⟩
  · exact Or.inl (immediate supply active sub hit (Or.inl closed))
  by_cases rule : a.2 ∉ M.S ∨ r ≤ visits M.σ x D B a
  · rw [← weight_eq] at rule positive
    exact Or.inl (immediate supply active sub positive (Or.inr ⟨rule,openPath⟩))
  exact Or.inr ⟨not_not.mp (not_or.mp rule).1,lt_of_not_ge (not_or.mp rule).2,
    Q,sub,openPath,weight_eq⟩

end ModularGame.Template
