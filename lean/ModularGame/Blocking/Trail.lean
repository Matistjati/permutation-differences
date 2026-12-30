import ModularGame.Blocking.Base

/-!
# Paths increasing a level function

A tight path is a finite set of directed arcs with a proof of
consecutive traversal. Strictly increasing levels exclude repeats,
so the set suffices for updating every capacity.
-/
set_option synthInstance.maxSize 512
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G]
  {N : Data G} {R : Dart G → Prop} {u v w : Vertex G}
  {l l' : Vertex G → ℕ} {P : Finset (Dart G)} {a : Dart G}

def Tight (N : Data G) (l : Vertex G → ℕ) (a : Dart G) :=
  l (N.toV a) = l (N.fromV a)+1

def Dual (N : Data G) (R : Dart G → Prop) (l : Vertex G → ℕ) :=
  l source = 0 ∧ ∀ a, R a → l (N.toV a) ≤ l (N.fromV a)+1

variable [DecidableEq G]

inductive Trail (N : Data G) (R : Dart G → Prop) (l : Vertex G → ℕ) :
    Vertex G → Vertex G → Finset (Dart G) → Prop
  | nil (u : Vertex G) : Trail N R l u u ∅
  | step {a : Dart G} {v : Vertex G} {P : Finset (Dart G)}
      (live : R a) (tight : Tight N l a) (tail : Trail N R l (N.toV a) v P) :
      Trail N R l (N.fromV a) v (insert a P)

namespace Trail
variable (p : Trail N R l u v P)
include p

theorem endpoints : l u ≤ l v ∧ (l u = l v → u=v) := by
  induction p with
  | nil => simp
  | step _ eq _ ih =>
    unfold Tight at eq
    have := ih.1
    exact ⟨by omega,fun _ => by omega⟩

theorem mem (h : a ∈ P) : R a ∧ Tight N l a ∧
    l u ≤ l (N.fromV a) ∧ l (N.toV a) ≤ l v ∧
    (l (N.toV a) = l v → N.toV a = v) := by
  induction p with
  | nil => simp at h
  | @step d v Q live tight tail ih =>
    rcases mem_insert.mp h with rfl|old
    · refine ⟨live,tight,le_rfl,?_⟩
      exact tail.endpoints
    obtain ⟨ok,eq,lo,hi,last⟩ := ih old
    unfold Tight at tight
    exact ⟨ok,eq,by omega,hi,last⟩

theorem lt (h : a ∈ P) : l (N.fromV a) < l v := by
  obtain ⟨_,eq,_,le,_⟩ := p.mem h
  unfold Tight at eq
  omega

theorem fresh (tight : Tight N l a) (eq : N.toV a = u) : a ∉ P := by
  intro hit
  have b := (p.mem hit).2.2.1
  unfold Tight at tight
  rw [eq] at tight
  omega

theorem length : l u + P.card = l v := by
  induction p with
  | nil => simp
  | step _ tight rest ih =>
    rw [card_insert_of_notMem (rest.fresh tight rfl)]
    unfold Tight at tight
    omega

theorem first (ne : u ≠ v) :
    ∃ a Q, N.fromV a=u ∧ R a ∧ Tight N l a ∧ Trail N R l (N.toV a) v Q ∧
      P=insert a Q := by
  cases p with
  | nil => exact (ne rfl).elim
  | step live tight tail => exact ⟨_,_,rfl,live,tight,tail,rfl⟩

theorem suffix (h : a ∈ P) : ∃ Q ⊆ P, Trail N R l (N.toV a) v Q := by
  induction p with
  | nil => simp at h
  | @step d v Q _ _ rest ih =>
    rcases mem_insert.mp h with rfl | old
    · exact ⟨_,subset_insert _ _,rest⟩
    obtain ⟨T,sub,s⟩ := ih old
    exact ⟨T,sub.trans (subset_insert _ _),s⟩

theorem append (eq : N.fromV a = v) (live : R a) (tight : Tight N l a) :
    Trail N R l u (N.toV a) (insert a P) := by
  induction p with
  | nil =>
    rw [← eq]
    exact .step live tight (.nil _)
  | step r e _ ih =>
    rw [insert_comm]
    exact .step r e (ih eq)

theorem min_length (d : Dual N R l') : l' v ≤ l' u + P.card := by
  induction p with
  | nil => simp
  | step live tight rest ih =>
    rw [card_insert_of_notMem (rest.fresh tight rfl)]
    have := d.2 _ live
    omega

theorem retighten (d : Dual N R l') (eq : l' v = l' u + P.card) :
    Trail N R l' u v P := by
  induction p with
  | nil => exact .nil _
  | step live tight rest ih =>
    rw [card_insert_of_notMem (rest.fresh tight rfl)] at eq
    have := d.2 _ live
    have := rest.min_length d
    exact .step live (by unfold Tight; omega) (ih (by omega))

theorem telescope (z : Vertex G → ℤ) :
    ∑ d ∈ P, (z (N.toV d) - z (N.fromV d)) = z v-z u := by
  induction p with
  | nil => simp
  | step _ tight rest ih =>
    rw [sum_insert (rest.fresh tight rfl),ih]
    omega

end Trail
end ModularGame.Blocking

