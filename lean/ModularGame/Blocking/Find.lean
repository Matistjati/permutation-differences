import ModularGame.Blocking.Search

/-!
# Backtracking and charging each discarded pointer once
-/
set_option synthInstance.maxSize 512
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {R : Dart G → Prop} {l : Vertex G → ℕ}
  {E W : Finset (Dart G)} {u : Vertex G}
  {r : Option (Finset (Dart G))} {c : ℕ}

theorem Search.bound (run : Search N R l u E W r c)
    (layer : Layered N l E) (all : Covers N R l E) : Found N R l u E W r c := by
  induction run with
  | sinkHit E =>
    exact ⟨Subset.refl _,fun _ h _ => h,all,Trail.nil _,by simp [lengthOf,add_comm]⟩
  | @stuck u E ne out =>
    refine ⟨Subset.refl _,fun _ h _ => h,all,?_,by simp [lengthOf,add_comm]⟩
    intro P p
    obtain ⟨a,Q,eq,_,_,_,hp⟩ := p.first ne
    exact out a (all _ _ p (by rw [hp]; exact mem_insert_self _ _)) eq
  | @skip a E W r c mem off _ ih =>
    have h := ih (layer.sub (erase_subset _ _)) (all.skip off)
    refine ⟨h.sub.trans (erase_subset _ _),?_,h.cover,h.answer,?_⟩
    · intro d hd le
      exact h.keep d (mem_erase.mpr ⟨by rintro rfl; omega,hd⟩) le
    have := h.charge
    have := card_erase_add_one mem
    omega
  | @descend a E W P c mem live _ ih =>
    have h := ih layer all
    have step := (layer a mem).1
    have tail : Trail N R l (N.toV a) sink P := h.answer
    refine ⟨h.sub,?_,h.cover,Trail.step live step tail,?_⟩
    · intro d hd le
      exact h.keep d hd (by unfold Tight at step; omega)
    have bill := h.charge
    rw [lengthOf] at bill
    rw [lengthOf,card_insert_of_notMem (tail.fresh step rfl)]
    omega
  | @backtrack a E W T r c b mem _ _ _ child next =>
    have h := child layer all
    have step := (layer a mem).1
    unfold Tight at step
    have old := h.keep a mem (by omega)
    have dead : ∀ P, ¬Trail N R l (N.toV a) sink P := h.answer
    have k := next (layer.sub ((erase_subset _ _).trans h.sub)) (h.cover.back dead)
    refine ⟨k.sub.trans ((erase_subset _ _).trans h.sub),?_,k.cover,k.answer,?_⟩
    · intro d hd le
      have low := h.keep d hd (by omega)
      exact k.keep d (mem_erase.mpr ⟨by rintro rfl; omega,low⟩) le
    have bill := h.charge
    rw [lengthOf] at bill
    have := k.charge
    have := card_erase_add_one old
    omega

theorem find {E : Finset (Dart G)} (layer : Layered N l E) (all : Covers N R l E)
    (u : Vertex G) : ∃ W r c, Search N R l u E W r c := by
  by_cases endAt : u = sink
  · subst u; exact ⟨_,_,_,.sinkHit E⟩
  by_cases step : ∃ a ∈ E, N.fromV a = u
  · obtain ⟨a,mem,rfl⟩ := step
    by_cases live : R a
    · obtain ⟨eq,lt⟩ := layer a mem
      unfold Tight at eq
      obtain ⟨W,r,c,child⟩ := find layer all (N.toV a)
      cases r with
      | some P => exact ⟨_,_,_,.descend mem live child⟩
      | none =>
        have h := child.bound layer all
        have old := h.keep a mem (by omega)
        have dead : ∀ P, ¬Trail N R l (N.toV a) sink P := h.answer
        have sub := (erase_subset a W).trans h.sub
        have small : (W.erase a).card < E.card :=
          (card_erase_lt_of_mem old).trans_le (card_le_card h.sub)
        obtain ⟨T,s,b,next⟩ := find (layer.sub sub) (h.cover.back dead) (N.fromV a)
        exact ⟨_,_,_,.backtrack mem live child next⟩
    have small := card_erase_lt_of_mem mem
    obtain ⟨T,s,b,next⟩ := find (layer.sub (erase_subset _ _)) (all.skip live) (N.fromV a)
    exact ⟨_,_,_,.skip mem live next⟩
  push Not at step
  exact ⟨_,_,_,.stuck endAt step⟩
termination_by (l sink-l u,E.card)
decreasing_by
  all_goals
    subst_vars
    try unfold Tight at *
    first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

end ModularGame.Blocking
