import ModularGame.Blocking.Trail

/-!
# Current-arc depth-first search

The set E contains the outgoing pointers that have not yet been
skipped. A failed recursive descent deletes its incoming arc.
A successful descent leaves the pointer in place. We count one
unit for each recursive call, including dead ends and the sink.
-/
set_option synthInstance.maxSize 512
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {R : Dart G → Prop} {l : Vertex G → ℕ}
  {E W T P : Finset (Dart G)} {a : Dart G} {u : Vertex G}
  {r : Option (Finset (Dart G))} {c : ℕ}

def Layered (N : Data G) (l : Vertex G → ℕ) (E : Finset (Dart G)) :=
  ∀ a ∈ E, Tight N l a ∧ l (N.fromV a) < l sink

def Covers (N : Data G) (R : Dart G → Prop) (l : Vertex G → ℕ) (E : Finset (Dart G)) :=
  ∀ u P, Trail N R l u sink P → P ⊆ E

omit [DecidableEq G] in
theorem Layered.sub (h : Layered N l E) (le : W ⊆ E) : Layered N l W :=
  fun a ha => h a (le ha)

theorem Covers.skip (h : Covers N R l E) (off : ¬ R a) : Covers N R l (E.erase a) := by
  intro u P p d hd
  exact mem_erase.mpr ⟨by rintro rfl; exact off (p.mem hd).1,h u P p hd⟩

theorem Covers.back (h : Covers N R l E)
    (dead : ∀ P, ¬Trail N R l (N.toV a) sink P) : Covers N R l (E.erase a) := by
  intro u P p d hd
  refine mem_erase.mpr ⟨?_,h u P p hd⟩
  rintro rfl
  obtain ⟨_,_,suffix⟩ := p.suffix hd
  exact dead _ suffix

inductive Search (N : Data G) (R : Dart G → Prop) (l : Vertex G → ℕ) :
    Vertex G → Finset (Dart G) → Finset (Dart G) → Option (Finset (Dart G)) → ℕ → Prop
  | sinkHit (E : Finset (Dart G)) : Search N R l sink E E (some ∅) 1
  | stuck {u : Vertex G} {E : Finset (Dart G)}
      (ne : u ≠ sink) (out : ∀ a ∈ E, N.fromV a ≠ u) : Search N R l u E E none 1
  | skip {a : Dart G} {E W : Finset (Dart G)} {r : Option (Finset (Dart G))} {c : ℕ}
      (mem : a ∈ E) (off : ¬R a)
      (next : Search N R l (N.fromV a) (E.erase a) W r c) :
      Search N R l (N.fromV a) E W r (c+1)
  | descend {a : Dart G} {E W P : Finset (Dart G)} {c : ℕ}
      (mem : a ∈ E) (live : R a) (child : Search N R l (N.toV a) E W (some P) c) :
      Search N R l (N.fromV a) E W (some (insert a P)) (c+1)
  | backtrack {a : Dart G} {E W T : Finset (Dart G)} {r : Option (Finset (Dart G))}
      {c b : ℕ} (mem : a ∈ E) (live : R a)
      (child : Search N R l (N.toV a) E W none c)
      (next : Search N R l (N.fromV a) (W.erase a) T r b) :
      Search N R l (N.fromV a) E T r (c+b+1)

def lengthOf : Option (Finset (Dart G)) → ℕ
  | none => 0
  | some P => P.card

structure Found (N : Data G) (R : Dart G → Prop) (l : Vertex G → ℕ)
    (u : Vertex G) (E W : Finset (Dart G)) (r : Option (Finset (Dart G))) (c : ℕ) : Prop where
  sub : W ⊆ E
  keep : ∀ d ∈ E, l (N.fromV d) < l u → d ∈ W
  cover : Covers N R l W
  answer : match r with
    | none => ∀ P, ¬ Trail N R l u sink P
    | some P => Trail N R l u sink P
  charge : c+2*W.card ≤ 2*E.card+lengthOf r+1

end ModularGame.Blocking
