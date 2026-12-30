import ModularGame.Blocking.Find
import ModularGame.Blocking.Host

/-!
# A phase of unit augmentations

The initial labels stay dual feasible. Newly positive reverse arcs
point down, so no deleted pointer has to be restored. Either the
requested integer value is reached, or every tight path is blocked.
-/
set_option synthInstance.maxSize 512
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f g : Arc G → ℕ} {l : Vertex G → ℕ}
  {E W P : Finset (Dart G)} {k j c goal : ℕ}

inductive Pass (N : Data G) (l : Vertex G → ℕ) (goal : ℕ) :
    ℕ → (Arc G → ℕ) → Finset (Dart G) → ℕ → (Arc G → ℕ) → ℕ → Prop
  | hit (f : Arc G → ℕ) (E : Finset (Dart G)) : Pass N l goal goal f E goal f 0
  | blocked {k c : ℕ} {f : Arc G → ℕ} {E W : Finset (Dart G)}
      (short : k < goal) (search : Search N (N.residual f) l source E W none c) :
      Pass N l goal k f E k f c
  | advance {k j c b : ℕ} {f g : Arc G → ℕ} {E W P : Finset (Dart G)}
      (short : k < goal) (search : Search N (N.residual f) l source E W (some P) c)
      (rest : Pass N l goal (k+1) (push f P) W j g b) :
      Pass N l goal k f E j g (c+P.card+b)

theorem Route.covers (p : Route N f l P) (h : Covers N (N.residual f) l W) :
    Covers N (N.residual (push f P)) l W := fun _ _ trail => h _ _ (p.old_path trail)

theorem pass {k : ℕ} {f : Arc G → ℕ} {E : Finset (Dart G)}
    (small : k ≤ goal) (layer : Layered N l E) (all : Covers N (N.residual f) l E) :
    ∃ j g c, Pass N l goal k f E j g c := by
  rcases small.eq_or_lt with rfl|lt
  · exact ⟨_,_,_,.hit f E⟩
  obtain ⟨W,r,c,search⟩ := find layer all source
  cases r with
  | none => exact ⟨_,_,_,.blocked lt search⟩
  | some P =>
    have h := search.bound layer all
    have p : Route N f l P := h.answer
    obtain ⟨j,g,b,rest⟩ := pass (Nat.succ_le_of_lt lt) (layer.sub h.sub) (p.covers h.cover)
    exact ⟨_,_,_,.advance lt search rest⟩
termination_by goal-k
decreasing_by omega

structure Passed (N : Data G) (l : Vertex G → ℕ) (goal k j : ℕ)
    (g : Arc G → ℕ) (E : Finset (Dart G)) (c : ℕ) : Prop where
  ok : Sound N j g
  dual : Dual N (N.residual g) l
  lo : k ≤ j
  hi : j ≤ goal
  result : j=goal ∨ ∀ P, ¬Route N g l P
  price : c ≤ 2*E.card+(2*l sink+1)*(j-k)+1

theorem Pass.bound (run : Pass N l goal k f E j g c) (ok : Sound N k f)
    (dual : Dual N (N.residual f) l) (layer : Layered N l E)
    (all : Covers N (N.residual f) l E) : Passed N l goal k j g E c := by
  induction run with
  | hit => exact ⟨ok,dual,le_rfl,le_rfl,Or.inl rfl,Nat.zero_le _⟩
  | blocked short search =>
    have h := search.bound layer all
    refine ⟨ok,dual,le_rfl,short.le,Or.inr h.answer,?_⟩
    have := h.charge
    rw [lengthOf] at this
    omega
  | @advance k j c b f g E W P short search rest ih =>
    have h := search.bound layer all
    have p : Route N f l P := h.answer
    have done := ih (p.sound ok dual) (p.dual dual) (layer.sub h.sub) (p.covers h.cover)
    refine ⟨done.ok,done.dual,(Nat.le_succ k).trans done.lo,done.hi,done.result,?_⟩
    have charge := h.charge
    rw [lengthOf] at charge
    have length := p.length
    rw [dual.1,zero_add] at length
    have eq : j-k = j-(k+1)+1 := by have := done.lo; omega
    rw [eq,mul_add,mul_one]
    have := done.price
    omega

end ModularGame.Blocking
