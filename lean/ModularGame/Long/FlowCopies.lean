import ModularGame.Long.Front
import ModularGame.Long.FlowTrial

/-!
# Copy allocation for the flow case

A copy of every generator is made available for every position
and every possible slot in a final batch. Slot assignment happens
only after the representatives have been selected.
-/
open Finset
noncomputable section
namespace ModularGame.Long.Routed
open Flow.Split

variable {G I : Type*} [DecidableEq G] [DecidableEq I] {x : I → G}
  {D : Finset G} {Y : Finset I} {ℓ C : ℕ}

structure Copies (x : I → G) (Y : Finset I) (D : Finset G) (ℓ C : ℕ) where
  use : Fin ℓ → ↥D → Fin C → I
  avail : ∀ a g j, use a g j ∈ Y
  value : ∀ a g j, x (use a g j) = g.val
  distinct : ∀ {a b g g' i j}, use a g i = use b g' j → a = b ∧ i = j

omit [DecidableEq I] in
theorem copies (enough : ∀ g ∈ D, ℓ*C ≤ freq Y x g) : Nonempty (Copies x Y D ℓ C) := by
  let W (g : ↥D) := Y.filter (fun i => x i = g.val)
  have size (g : ↥D) : Fintype.card (Fin ℓ × Fin C) ≤ Fintype.card ↥(W g) := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    exact enough g.val g.property
  let e (g : ↥D) := (Function.Embedding.nonempty_of_card_le (size g)).some
  let pick (a : Fin ℓ) (g : ↥D) (i : Fin C) := (e g (a,i)).val
  have law (a : Fin ℓ) (g : ↥D) (i : Fin C) :
      pick a g i ∈ Y ∧ x (pick a g i) = g.val := mem_filter.mp (e g (a,i)).property
  refine ⟨pick,fun a g i => (law a g i).1,fun a g i => (law a g i).2,?_⟩
  intro a b g g' i j eq
  have same : g = g' := Subtype.ext ((law a g i).2.symm.trans
    ((congrArg x eq).trans (law b g' j).2))
  subst g'
  exact Prod.mk.inj ((e g).injective (Subtype.ext eq))

namespace Copies

def pool (a : Copies x Y D ℓ C) (c : Fin ℓ) :=
  univ.image (fun p : ↥D × Fin C => a.use c p.1 p.2)

omit [DecidableEq G] in
theorem mem (a : Copies x Y D ℓ C) (c : Fin ℓ) (g : ↥D) (i : Fin C) :
    a.use c g i ∈ a.pool c :=
  mem_image.mpr ⟨(g,i),mem_univ _,rfl⟩

omit [DecidableEq G] in
theorem sub (a : Copies x Y D ℓ C) (c : Fin ℓ) : a.pool c ⊆ Y := by
  intro i hi
  obtain ⟨p,_,rfl⟩ := mem_image.mp hi
  exact a.avail c p.1 p.2

omit [DecidableEq G] in
theorem separate (a : Copies x Y D ℓ C) {c d : Fin ℓ} (ne : c ≠ d) :
    Disjoint (a.pool c) (a.pool d) := by
  apply disjoint_left.mpr
  intro i h k
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  obtain ⟨q,_,eq⟩ := mem_image.mp k
  exact ne (a.distinct eq).1.symm

end Copies

variable [AddCommGroup G] [Fintype G] {σ : Equiv.Perm G}

def trail (w : Journey D σ) := univ.filter (fun q => 0 < w.visits q)

theorem trail_size (w : Journey D σ) : (trail w).card ≤ w.length := by
  rw [← w.visit_sum]
  unfold trail
  rw [← show (∑ q, if 0 < w.visits q then 1 else 0 : ℕ) = (univ.filter (fun q => 0 < w.visits q)).card by simp]
  exact sum_le_sum (fun q _ => by split <;> omega)

theorem trail_start (w : Journey D σ) : w.start ∈ trail w :=
  mem_filter.mpr ⟨mem_univ _,w.visits_start⟩

theorem trail_step {g : G} (h : g ∈ D) (w : Journey D σ) :
    trail w ⊆ trail (.step h w) := by
  intro q hq
  have le := (mem_filter.mp hq).2
  exact mem_filter.mpr ⟨mem_univ _,by rw [Journey.visits]; omega⟩

variable {M : Matching I G} {t : G} {X : Finset I} {V : Finset G}

theorem extend (a : Copies x Y D ℓ C) (c : Fin ℓ) (ext : Extends M x σ) (w : Journey D σ)
    (prior : Line M x σ t (σ.symm w.start) X V)
    (short : w.length ≤ C)
    (free : ∀ g (i : Fin C), i.val+1 < w.length → a.use c g i ∉ X)
    (occupied : ∀ q ∈ M.vacant x, w.visits q = 0) :
    Line M x σ t (σ.symm w.finish) (X ∪ a.pool c) (V ∪ trail w) := by
  induction w generalizing X V with
  | stop v => exact prior.mono subset_union_left subset_union_left
  | @step g hg w ih =>
    rw [Journey.length] at short free
    let i : Fin C := ⟨w.length-1,by omega⟩
    have pos := w.positive
    have fresh := free ⟨g,hg⟩ i (by unfold i; simp only; omega)
    have step : σ.symm (Journey.step hg w).start + x (a.use c ⟨g,hg⟩ i) = w.start := by
      rw [Journey.start,σ.symm_apply_apply,a.value]
      exact sub_add_cancel _ _
    have keeps (q : G) (hq : q ∈ M.vacant x) : w.visits q = 0 := by
      have low := occupied q hq
      rw [Journey.visits] at low
      omega
    have live : w.start ∉ M.vacant x := fun hit => (w.visits_start.ne' (keeps _ hit))
    have go := prior.advance ext fresh step live
    have rest (g' : ↥D) (i' : Fin C) (lt : i'.val+1 < w.length) :
        a.use c g' i' ∉ insert (a.use c ⟨g,hg⟩ i) X := by
      intro hit
      rcases mem_insert.mp hit with eq | used
      · have same := congrArg Fin.val (a.distinct eq).2
        unfold i at same
        simp only at same
        omega
      exact free g' i' (by omega) used
    apply (ih go (by omega) rest keeps).mono
    · exact union_subset (insert_subset (mem_union_right _ (a.mem _ _ _)) subset_union_left)
        subset_union_right
    exact union_subset (insert_subset
      (mem_union_right _ (trail_step hg w (trail_start w))) subset_union_left)
      ((trail_step hg w).trans subset_union_right)

end ModularGame.Long.Routed
