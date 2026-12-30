import ModularGame.Reserve.Cap
import ModularGame.Expected.Main
import ModularGame.Adaptive.Fifth

/-!
# The algorithm tree

The recursive constructor fixes one padded list per quotient class.
Each list is solved by the child algorithm, whose result supplies the
two actual permutations. A single postprocessing policy is valid
for every possible tuple of correct answers.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve

universe u v
abbrev Child := ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
  (H → H) → Report → Equiv.Perm H → Equiv.Perm H → Prop

variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {x : I → G} {T w Λ L M F : ℕ} {S : Finset G}
  {a b : I ≃ G} {r : Report} {child : Child.{u}}

inductive Layer (child : Child.{u}) (x : I → G) (T w Λ : ℕ) :
    Report → (I ≃ G) → (I ≃ G) → Prop
  | fourth {a b : I ≃ G} {c : ℝ} {cost done : ℕ → ℝ}
      (small : T < Λ^100) (run : Expected.Run x (T*Λ^25) w a b c cost done) :
      Layer child x T w Λ ⟨c,1,cost,done⟩ a b
  | heavy {L M : ℕ} {Y : Finset G} {H : Hierarchy.Profile G L} {d : G} {a b : I ≃ G}
      {z : ℕ} {c : ℝ} {cost done : ℕ → ℝ}
      (large : Base (Fintype.card G) T w Λ L M)
      (counts : H.f = freq univ x) (picked : H.Y = Y) (inside : d ∈ Y)
      (proc : Hierarchy.Process H x w (Fintype.card G) (Hierarchy.start d) c cost done)
      (route : Hierarchy.Route H x w (Fintype.card G) (Hierarchy.start d) a b z) :
      Layer child x T w Λ
        ((Report.mk c 1 cost done).add (↑(Fintype.card G*w:ℕ):ℝ)) a b
  | short {L M F : ℕ} {a b : I ≃ G} {r : Report}
      (large : Size (Fintype.card G) T w Λ L M F)
      (short : startHoles F L ≤ 2*L) (run : DirectOutput x F L w r a b) :
      Layer child x T w Λ (r.add (initCap (Fintype.card G) L Λ)) a b
  | walk {L M F : ℕ} {S : Finset G} {a b : I ≃ G} {r : Report} {k : Kit I}
      (h : Setup x S T w Λ L M F) (run : WalkOutput h k r a b) :
      Layer child x T w Λ (r.add (initCap (Fintype.card G) L Λ)).retry a b
  | subgroup {L M F : ℕ} {S : Finset G} {a b : I ≃ G}
      {K : AddSubgroup G} [Fintype K] [Fintype (G ⧸ K)]
      {kids : (G ⧸ K) → Report} {p t : (G ⧸ K) → Equiv.Perm K}
      {f : Family.Returns K → Report} (h : Setup x S T w Λ L M F)
      (d : Family h K) (post : d.Post f)
      (calls : ∀ i, child K (d.z i) (kids i) (p i) (t i))
      (sums : d.Answers p t)
      (out : d.Reply p t (f (p,t)) a b) :
      Layer child x T w Λ ((d.total kids).add (initCap (Fintype.card G) L Λ)) a b

theorem Layer.sum (run : Layer child x T w Λ r a b) : ∀ i, x i = a i + b i := by
  cases run with
  | fourth _ h => exact h.result
  | heavy _ _ _ _ _ route => exact route.result
  | short _ _ h => exact h.sum
  | walk _ h => exact h.sum
  | subgroup _ _ _ _ _ out => exact out.sum

def program (w Λ : ℕ) : ℕ → Child.{u}
  | 0 => fun _ _ _ _ _ _ _ _ => False
  | j+1 => fun H _ _ _ z => Layer (program w Λ j) z (Adaptive.rounded (Fintype.card H)) w Λ

def Achieved (child : Child.{u}) (x : I → G) (T w Λ : ℕ) (price : ℝ) :=
  ∃ (r : Report) (a b : I ≃ G), Layer child x T w Λ r a b ∧
    r.Limits ∧ r.chance = 1 ∧ r.pay ≤ price

theorem Achieved.enlarge {c e : ℝ} (q : Achieved child x T w Λ c) (le : c ≤ e) :
    Achieved child x T w Λ e := by
  obtain ⟨r,a,b,tr,lim,ok,cap⟩ := q
  exact ⟨r,a,b,tr,lim,ok,cap.trans le⟩

end ModularGame.Reserve
