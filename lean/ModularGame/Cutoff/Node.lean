import ModularGame.Cutoff.Fourth
import ModularGame.Cutoff.Last
import ModularGame.Cutoff.Walk
import ModularGame.Cutoff.Dense
import ModularGame.Cutoff.Return

/-!
# One cutoff through the entire tree

Each retry uses the current cutoff, including retries in the children
of a subgroup call. The continuation of a call still receives the
entire tuple that was emitted. We preserve the limiting price and
the limiting expectation of every function of the two permutations.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

universe u v
abbrev ChildRun := ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    (H → H) → Run (Pair H H) → Prop

variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {x : I → G} {T w Λ : ℕ} {r : Report} {sub : Branch.{u}} {kids : ChildRun.{u}}
  {E : Answers I G} {paid : ℕ → ℝ}

inductive Tree (kids : ChildRun.{u}) (x : I → G) (T w Λ : ℕ) :
    Run (Pair I G) → Prop
  | fourth {a : Run (Pair I G)} (small : T < Λ^100) (run : Small x (T*Λ^25) w a) :
      Tree kids x T w Λ a
  | heavy {L M : ℕ} {H : Hierarchy.Profile G L} {d : G} {c : ℝ}
      {cost done : ℕ → ℝ} {E : Answers I G}
      (large : Base (Fintype.card G) T w Λ L M)
      (counts : H.f = freq univ x) (inside : d ∈ H.Y)
      (proc : Hierarchy.Emits H x w (Fintype.card G) (Hierarchy.start d) c cost done E) :
      Tree kids x T w Λ ((Run.mk E cost).add (↑(Fintype.card G*w:ℕ):ℝ))
  | short {L M F : ℕ} {a : Run (Pair I G)}
      (large : Size (Fintype.card G) T w Λ L M F)
      (stop : startHoles F L ≤ 2*L) (run : Short x F L w a) :
      Tree kids x T w Λ (a.add (initCap (Fintype.card G) L Λ))
  | walk {L M F : ℕ} {S : Finset G} {k : Kit I} {a : Run (Pair I G)}
      (h : Setup x S T w Λ L M F) (run : Tried h k a) :
      Tree kids x T w Λ (a.add (initCap (Fintype.card G) L Λ)).retry
  | subgroup {L M F : ℕ} {S : Finset G}
      {K : AddSubgroup G} [Fintype K] [Fintype (G ⧸ K)]
      {child : (G ⧸ K) → Run (Pair K K)} {a : Run (Pair I G)}
      (h : Setup x S T w Λ L M F) (d : Family h K) (post : Returned d child a)
      (calls : ∀ i, kids K (d.z i) (child i)) :
      Tree kids x T w Λ (a.add (initCap (Fintype.card G) L Λ))

def children (w Λ : ℕ) : ℕ → ChildRun.{u}
  | 0 => fun _ _ _ _ _ _ => False
  | j+1 => fun H _ _ _ z => Tree (children w Λ j) z (Adaptive.rounded (Fintype.card H)) w Λ

def Fits (sub : Branch.{u}) (kids : ChildRun.{u}) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    ∀ {z : H → H} {r : Report} {E : Answers H H} {paid : ℕ → ℝ}, sub H z r E paid →
      ∃ b, kids H z b ∧ Same (Sums z) ⟨E,paid⟩ b

theorem node (lower : Fits sub kids) (run : Node sub x T w Λ r E paid)
    (size : Fintype.card I = Fintype.card G) :
    ∃ b, Tree kids x T w Λ b ∧ Same (Sums x) ⟨E,paid⟩ b := by
  cases run with
  | fourth tiny act =>
    obtain ⟨b,run,same⟩ := small act size
    exact ⟨b,.fourth tiny run,same⟩
  | heavy large counts inside act =>
    exact ⟨_,.heavy large counts inside act,(frequent act size).add (Nat.cast_nonneg _)⟩
  | short large stop act =>
    obtain ⟨b,run,same⟩ := short act size
    exact ⟨_,.short large stop run,same.add (overhead_nonneg _ _ _)⟩
  | walk h act =>
    obtain ⟨b,run,same⟩ := try_pool act
    exact ⟨_,.walk h run,restart act same⟩
  | subgroup h d post calls =>
    choose child smallCall same using fun i => lower _ (calls i)
    obtain ⟨b,after,price⟩ := returns post same
    exact ⟨_,.subgroup h d after smallCall,price.add (overhead_nonneg _ _ _)⟩

theorem fits (w Λ j : ℕ) : Fits (nested.{u} w Λ j) (children w Λ j) := by
  induction j with
  | zero =>
    intro H _ _ _ z r E paid run
    exact False.elim run
  | succ j ih =>
    intro H _ _ _ z r E paid run
    rw [nested] at run
    rw [children]
    exact node ih run rfl

def Uniform (x : I → G) (w Λ : ℕ) (b : Run (Pair I G)) :=
  ∃ (_ : Nonempty I), Tree (children w Λ (w-1)) x (Adaptive.rounded (Fintype.card G)) w Λ b

omit [Nonempty I] in
theorem uniform (size : Fintype.card I = Fintype.card G) (run : fifthTree x w Λ r E paid) :
    ∃ b, Uniform x w Λ b ∧ Same (Sums x) ⟨E,paid⟩ b := by
  obtain ⟨ne,tree⟩ := run
  let _ : Nonempty I := ne
  obtain ⟨b,exec,price⟩ := node (fits w Λ (w-1)) tree size
  exact ⟨_,⟨ne,exec⟩,price⟩

end ModularGame.Cutoff
