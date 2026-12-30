import ModularGame.Outputs.Fourth
import ModularGame.Outputs.Last
import ModularGame.Outputs.Pool
import ModularGame.Outputs.ReturnLaw
import ModularGame.Reserve.Every

/-!
# An algorithm with its actual distribution on output pairs

This is the distribution-valued counterpart to Reserve.Layer.
The index E evaluates every real test of the output, at each cutoff.
The charge reported at subgroup nodes uses the postprocessing policy
on the entire returned tuple. The scalar bound is verified separately.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

universe u v
abbrev Branch := ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    (H → H) → Report → Answers H H → (ℕ → ℝ) → Prop

variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {x : I → G} {T w Λ : ℕ} {a b : I ≃ G} {r : Report}
  {child : Child.{u}} {sub : Branch.{u}} {E : Answers I G} {paid : ℕ → ℝ}

inductive Node (sub : Branch.{u}) (x : I → G) (T w Λ : ℕ) :
    Report → Answers I G → (ℕ → ℝ) → Prop
  | fourth {c : ℝ} {cost done : ℕ → ℝ} {E : Answers I G}
      (small : T < Λ^100) (run : Fourth x (T*Λ^25) w c cost done E) :
      Node sub x T w Λ ⟨c,1,cost,done⟩ E cost
  | heavy {L M : ℕ} {H : Hierarchy.Profile G L} {d : G} {c : ℝ}
      {cost done : ℕ → ℝ} {E : Answers I G}
      (large : Base (Fintype.card G) T w Λ L M)
      (counts : H.f = freq univ x) (inside : d ∈ H.Y)
      (proc : Hierarchy.Emits H x w (Fintype.card G) (Hierarchy.start d) c cost done E) :
      Node sub x T w Λ ((Report.mk c 1 cost done).add (↑(Fintype.card G*w:ℕ):ℝ)) E
        (fun t => (↑(Fintype.card G*w:ℕ):ℝ)+cost t)
  | short {L M F : ℕ} {r : Report} {E : Answers I G}
      (large : Size (Fintype.card G) T w Λ L M F)
      (stop : startHoles F L ≤ 2*L) (run : Last x F L w r E) :
      Node sub x T w Λ (r.add (initCap (Fintype.card G) L Λ)) E
        (fun t => initCap (Fintype.card G) L Λ + r.cost t)
  | walk {L M F : ℕ} {S : Finset G} {r : Report} {k : Kit I} {E : Answers I G}
      (h : Setup x S T w Λ L M F) (run : Pool h k r E) :
      Node sub x T w Λ (r.add (initCap (Fintype.card G) L Λ)).retry
        (retry r.done E) (r.add (initCap (Fintype.card G) L Λ)).retry.cost
  | subgroup {L M F : ℕ} {S : Finset G}
      {K : AddSubgroup G} [Fintype K] [Fintype (G ⧸ K)]
      {kids : (G ⧸ K) → Report} {out : (G ⧸ K) → Answers K K}
      {bills : (G ⧸ K) → ℕ → ℝ} {f : Family.Returns K → Report}
      {g : Family.Returns K → Answers I G} (h : Setup x S T w Λ L M F)
      (d : Family h K) (post : ReturnsLaw d f g)
      (calls : ∀ i, sub K (d.z i) (kids i) (out i) (bills i)) :
      Node sub x T w Λ ((d.total kids).add (initCap (Fintype.card G) L Λ))
        (thenDraw (together out collect) g)
        (fun t => initCap (Fintype.card G) L Λ + familyPrice bills f (together out collect) t)

def nested (w Λ : ℕ) : ℕ → Branch.{u}
  | 0 => fun _ _ _ _ _ _ _ _ => False
  | j+1 => fun H _ _ _ z => Node (nested w Λ j) z (Adaptive.rounded (Fintype.card H)) w Λ

def Lifts (child : Child.{u}) (sub : Branch.{u}) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    ∀ {z : H → H} {r : Report} {p t : Equiv.Perm H}, ∑ i, z i = 0 → child H z r p t →
      ∃ E paid, sub H z r E paid

theorem node (lifts : Lifts child sub) (tp : 0 < T) (lp : 0 < Λ)
    (zero : ∑ i, x i = 0) (run : Layer child x T w Λ r a b) :
    ∃ E paid, Node sub x T w Λ r E paid := by
  have size := Fintype.card_congr a
  cases run with
  | fourth small act =>
    obtain ⟨_,out⟩ := fourth size zero (by positivity) act
    exact ⟨_,_,.fourth small out⟩
  | heavy large counts same inside proc _ =>
    rw [← same] at inside
    obtain ⟨_,out⟩ := proc.emits
    exact ⟨_,_,.heavy large counts inside out⟩
  | short large stop act =>
    obtain ⟨_,q⟩ := last act.1
    exact ⟨_,_,.short large stop q⟩
  | walk h act =>
    obtain ⟨_,q⟩ := pool act.used
    exact ⟨_,_,.walk h q⟩
  | subgroup h d post calls _ _ =>
    obtain ⟨_,q⟩ := return_exists post
    choose out bills paths using fun i => lifts _ (d.balanced i) (calls i)
    exact ⟨_,_,.subgroup h d q paths⟩

theorem lifts (w : ℕ) {Λ : ℕ} (lp : 0 < Λ) (j : ℕ) :
    Lifts (program.{u} w Λ j) (nested w Λ j) := by
  induction j with
  | zero =>
    intro H _ _ _ z r p t _ run
    exact False.elim run
  | succ j ih =>
    intro H _ _ _ z r p t zero run
    rw [program] at run
    rw [nested]
    exact node ih (round_pos _ Fintype.card_pos) lp zero run

end ModularGame.Outputs
