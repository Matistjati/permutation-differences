import ModularGame.Long.Spin
import ModularGame.Support.Continuation

/-!
# Realizing the result of a greedy walk scan

The scan may retain any number of offers. First cap that number
at the remaining room, then run both reflections. The online test
uses only the actual number of inserted labels and the integer
parameters of the trial.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Operational.Early
open Virtual Samples Scale Long

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {X : Finset I}
  {w Q R r C : ℕ} {h k : G} {E A : Finset G} {p : G → Offer I G}

structure Kept (M : Matching I G) (x : I → G) (h k : G) (X : Finset I)
    (p : G → Offer I G) (A : Finset G) (R : ℕ) where
  S : Finset G
  T : Finset G
  next : Matching I G
  fee : ℕ
  sub : S ⊆ A
  size : S.card = min (M.holes.card-R) A.card
  run : Gain M next x h k X p S T fee

def keep (ok : M.Valid x) (all : Chosen M x h k X p A) (R : ℕ) :
    Kept M x h k X p A R := by
  let _ : Nonempty I := ⟨(p h).final⟩
  let room := M.holes.card-R
  have pick := exists_subset_card_eq (min_le_right room A.card)
  have out := (all.restrict pick.choose_spec.1).realize ok
  exact ⟨_,_,_,_,pick.choose_spec.1,pick.choose_spec.2,out.choose_spec.choose_spec.choose_spec⟩

theorem Kept.enough (a : Kept M x h k X p A R)
    (many : M.holes.card*Q ≤ 32*C*E.card)
    (out : Marks.Result E M.holes (markedHoles M x h p) (conflicts M p E) r k A) :
    sufficient (Fintype.card G) M.holes.card Q C r (M.holes.card-R) a.T.card := by
  have size := a.size
  rcases le_total (M.holes.card-R) A.card with left|right
  · rw [min_eq_left left] at size
    exact Or.inl (size.symm.le.trans a.run.size)
  rw [min_eq_right right] at size
  have bound : E.card*M.holes.card ≤
      1024*Fintype.card G*(1+8*r)*a.T.card :=
    out.size.trans ((Nat.mul_le_mul_left _ (size.symm.le.trans a.run.size)).trans_eq (by ring))
  exact Or.inr (by linarith only [Nat.mul_le_mul_right M.holes.card many,
    Nat.mul_le_mul_left (32*C) bound])

theorem Kept.reached (a : Kept M x h k X p A R) (ok : M.Valid x)
    (le : R ≤ M.holes.card)
    (hit : sufficient (Fintype.card G) M.holes.card Q (moment 256 w) (ratio 5 w)
      (M.holes.card-R) a.T.card) :
    Support.Reached x M.holes.card w Q R a.next := by
  have cap := (card_le_card a.run.sub).trans (a.size.le.trans (min_le_left _ _))
  have eq : a.next.holes.card + a.T.card = M.holes.card := by
    have bound := a.run.valid.card_used_le
    rw [a.run.valid.card_holes,ok.card_holes,a.run.count]
    rw [a.run.count] at bound
    omega
  exact ⟨a.run.valid,by omega,by omega,by
    rw [show M.holes.card-a.next.holes.card = a.T.card by omega]; exact hit⟩

def Kept.spin (a : Kept M x h k X p A R) (ok : M.Valid x)
    (le : R ≤ M.holes.card) (w Q : ℕ) :
    Spin (Support.Reached x M.holes.card w Q R) :=
  Spin.test (sufficient (Fintype.card G) M.holes.card Q (moment 256 w) (ratio 5 w)
    (M.holes.card-R) a.T.card) (fun hit => Spin.accept (a:=a.next) (a.reached ok le hit))

theorem Kept.spin_mass (a : Kept M x h k X p A R) (ok : M.Valid x)
    (le : R ≤ M.holes.card)
    (many : M.holes.card*Q ≤ 32*moment 256 w*E.card)
    (out : Marks.Result E M.holes (markedHoles M x h p) (conflicts M p E) (ratio 5 w) k A) :
    1 ≤ (a.spin ok le w Q).mass := by
  rw [spin,Spin.test,dite_eq_left (a.enough many out)]
  exact le_rfl

end ModularGame.Operational.Early
