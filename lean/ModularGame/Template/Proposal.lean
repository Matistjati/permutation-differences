import ModularGame.Template.Assembly

/-!
# Prepending a first step and executing a scan

The fresh tail is h−z for an unused destination z. It can start
occupied. The old head of that first step is the start of the core.
Each template is charged at most once in a compatible selection.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G J I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : State G} {h : G} {B U : Finset G} {f g : G → ℕ} {u : ℕ}

theorem propose [Nonempty J] {L : Finset J} {tail old z : J → G}
    (left : Set.InjOn tail ↑L) (right : Set.InjOn old ↑L)
    (paid : ∀ i ∈ L, tail i + z i = M.σ (old i)) (inside : L.image old ⊆ M.S)
    (safe : ∀ i ∈ L, tail i ∈ M.S → tail i ∈ L.image old ∨ h-tail i ∈ unused M)
    (heads : L.image old ⊆ U) (tails : L.image tail ⊆ U)
    (cap : ∀ d, freq L z d ≤ f d) (gain : u ≤ (L.image old ∩ B).card) :
    Proposal M B h U f u := by
  let T := L.image old
  let p (v : G) := if v ∈ T then tail (Function.invFunOn old ↑L v) else v
  have move (i : J) (hi : i ∈ L) : p (old i) = tail i := by
    unfold p
    rw [ite_eq_left (show old i ∈ T from mem_image_of_mem _ hi),
      right.leftInvOn_invFunOn hi]
  refine ⟨T,p,⟨inside,fun i hi => ite_eq_right (mem_sdiff.mp hi).2,?_,?_⟩,heads,?_,?_,gain⟩
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [move i hi,move j hj] at eq
    exact congrArg old (left hi hj eq)
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [move i hi]
    exact safe _ hi
  · apply image_subset_iff.mpr
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [move i hi]
    exact tails (mem_image_of_mem _ hi)
  intro d
  apply le_trans _ (cap d)
  unfold T
  rw [freq,card_filter,sum_image right,freq,card_filter]
  apply sum_le_sum
  intro i hi
  rw [labels,move _ hi,← paid _ hi,add_sub_cancel_left]

omit [Fintype G] [AddCommGroup G] in
theorem close_inj {L : Block} {t : ℕ → G} {v : G} (inj : Set.InjOn t ↑L)
    (out : v ∉ L.image t) : Set.InjOn (label t v) ↑(close L) := by
  apply injective_iff.mpr
  intro d
  rw [close_count,degree_eq inj,mark]
  split_ifs <;> first | omega | grind

omit [Fintype G] [AddCommGroup G] in
theorem close_image (L : Block) (t : ℕ → G) (v : G) :
    (close L).image (label t v) = insert v (L.image t) := by
  rw [close,image_insert,image_image]
  rfl

variable {D r H : ℕ} {x : I → ℕ → G} {a : Rec I G}

def need (x : I → ℕ → G) (D : ℕ) (a : Rec I G) (d : G) :=
  freq (range D) (x a.1.1) d + mark a.2 d

theorem single (active : B ⊆ M.S) (c : Remains M B x D r a.1)
    (abundant : H ≤ visits M.σ x D B a.1)
    (fresh : start M.σ a ∉ points M.σ x D a.1)
    (avail : h-start M.σ a ∈ unused M) :
    Proposal M B h (vertices M.σ (points M.σ x D) a) (need x D a) H := by
  let p := path M.σ x D a.1
  obtain ⟨old,_,Q,sub,⟨b,trip⟩,hits⟩ := c
  let F := keep M p Q
  let S := F.image (head p)
  let w := start M.σ a
  have inc : F ⊆ range D := (keep_sub _ _ _).trans sub
  have tails : F.image p ⊆ points M.σ x D a.1 :=
    subset_union_left.trans (sub_points inc)
  have heads : S ⊆ points M.σ x D a.1 :=
    subset_union_right.trans (sub_points inc)
  have on : S ⊆ M.S := image_subset_iff.mpr (fun _ hi => (mem_filter.mp hi).2)
  have first : a.1.2 ∉ F.image (head p) := by
    intro hit
    have pos := freq_pos.mpr (image_mono (head p) (keep_sub M p Q) hit)
    have eq := trip.balance a.1.2
    have cap := trip.cap a.1.2
    rw [mark_self] at eq
    have bound : freq Q (head p) a.1.2 + 1 ≤ 1 := eq.ge.trans cap
    omega
  have al := close_inj (trip.left.mono (show (↑F : Set ℕ) ⊆ ↑Q from keep_sub M p Q))
    (show w ∉ F.image p from fun hit => fresh (tails hit))
  have ar := close_inj (trip.right.mono (show (↑F : Set ℕ) ⊆ ↑Q from keep_sub M p Q)) first
  apply propose (L:=close F) (z:=label (x a.1.1) a.2) al ar
  · rintro (_|i) hi
    · exact sub_add_cancel _ _
    exact traversal M.σ (x a.1.1) a.1.2 (mem_range.mp (inc (some_mem.mp hi)))
  · rw [close_image]
    exact insert_subset old on
  · rw [close_image]
    rintro (_|i) hi mem
    · exact Or.inr avail
    left
    have inF := some_mem.mp hi
    have use : p i ∈ insert a.1.2 (Q.image (head p)) :=
      trip.boundary (mem_image_of_mem _ (keep_sub _ _ _ inF))
    rcases mem_insert.mp use with eq|hit
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    rw [Hierarchy.heads]
    exact mem_inter.mpr ⟨hit,mem⟩
  · rw [close_image]
    exact (insert_subset (initial_mem _ _ _ _) heads).trans (subset_insert _ _)
  · rw [close_image]
    exact insert_subset_insert _ tails
  · intro d
    rw [close_count]
    exact Nat.add_le_add_right (card_le_card (filter_subset_filter _ inc)) _
  rw [close_image]
  rw [← hits] at abundant
  apply (abundant.trans (target_count active trip.right)).trans
  exact card_le_card (inter_subset_inter (remove_path M trip) (Subset.refl _))

end ModularGame.Template
