import ModularGame.Blocking.Trail

/-!
# Truncated breadth-first labels

The sentinel for an undiscovered vertex is one past the depth
limit. Every discovered vertex except the source has a predecessor
on the previous layer. A search for the sink stops expanding at
its layer.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G]
  {N : Data G} {R : Dart G → Prop} {u : Vertex G} {l : Vertex G → ℕ} {j : ℕ}

inductive Reach (N : Data G) (R : Dart G → Prop) : ℕ → Vertex G → Prop
  | start : Reach N R 0 source
  | step {d : Dart G} {i : ℕ} (before : Reach N R i (N.fromV d)) (ok : R d) :
      Reach N R (i+1) (N.toV d)

def near (N : Data G) (R : Dart G → Prop) (u : Vertex G) :=
  Nat.find (show ∃ i, Reach N R i u ∨ i=N.horizon+1 from ⟨_,.inr rfl⟩)

theorem reach_le (h : Reach N R j u) : near N R u ≤ j :=
  Nat.find_min' _ (.inl h)

theorem near_le (N : Data G) (R : Dart G → Prop) (u : Vertex G) :
    near N R u ≤ N.horizon+1 := Nat.find_min' _ (.inr rfl)

theorem reach_near (h : near N R u ≤ N.horizon) : Reach N R (near N R u) u :=
  (show Reach N R (near N R u) u ∨ near N R u=N.horizon+1 from Nat.find_spec
    (show ∃ i, Reach N R i u ∨ i=N.horizon+1 from ⟨_,.inr rfl⟩)).resolve_right
    (by omega)

theorem near_dual (N : Data G) (R : Dart G → Prop) : Dual N R (near N R) := by
  refine ⟨Nat.eq_zero_of_le_zero (reach_le .start),?_⟩
  intro d hd
  by_cases h : near N R (N.fromV d) ≤ N.horizon
  · exact reach_le (.step (reach_near h) hd)
  exact (near_le _ _ _).trans (by omega)

theorem predecessor (h : near N R u ≤ N.horizon) (ne : u ≠ source) :
    ∃ d, R d ∧ Tight N (near N R) d ∧ N.toV d=u := by
  have reached := reach_near h
  generalize eq : near N R u = k at reached
  cases reached with
  | start => exact (ne rfl).elim
  | @step d i before ok =>
    refine ⟨d,ok,?_,rfl⟩
    have low := reach_le before
    have high := (near_dual N R).2 d ok
    unfold Tight
    omega

theorem layers (next : j+1 ≤ N.horizon) :
    near N R u ≤ j+1 ↔ near N R u ≤ j ∨
      ∃ d, R d ∧ near N R (N.fromV d) ≤ j ∧ N.toV d=u := by
  constructor
  · intro h
    rcases eq_or_ne u source with rfl|ne
    · exact .inl ((near_dual N R).1.le.trans (Nat.zero_le _))
    obtain ⟨d,hd,level,rfl⟩ := predecessor (h.trans next) ne
    unfold Tight at level
    exact .inr ⟨d,hd,by omega,rfl⟩
  rintro (le | ⟨d,hd,le,rfl⟩)
  · omega
  exact ((near_dual N R).2 d hd).trans (by omega)

variable [DecidableEq G]

theorem path_to {u : Vertex G} (h : near N R u ≤ N.horizon) :
    ∃ P, Trail N R (near N R) source u P := by
  rcases eq_or_ne u source with rfl|ne
  · exact ⟨_,.nil _⟩
  obtain ⟨d,hd,eq,rfl⟩ := predecessor h ne
  have lt : near N R (N.fromV d) < near N R (N.toV d) := by unfold Tight at eq; omega
  obtain ⟨P,p⟩ := path_to (lt.le.trans h)
  exact ⟨_,p.append rfl hd eq⟩
termination_by near N R u

theorem raises (dual : Dual N R l) (le : l sink ≤ N.horizon)
    (blocked : ∀ P, ¬Trail N R l source sink P) :
    l sink < near N R sink := by
  by_contra! h
  obtain ⟨P,p⟩ := path_to (h.trans le)
  have length := p.length
  have bound := p.min_length dual
  rw [(near_dual N R).1,zero_add] at length
  exact blocked P (p.retighten dual (by rw [dual.1] at bound ⊢; omega))

end ModularGame.Blocking
