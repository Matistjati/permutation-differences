import ModularGame.Support.Pickup

/-!
# Finite decision trees for collecting an exchange pool

At each step the incoming occurrence may depend on all previous
outcomes. Conditional on acceptance every currently assigned
reference occurrence is equally likely. The mean charge includes
all rejection attempts.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support
open Matching Mixing Trade

abbrev Test (I G : Type*) := Matching I G → Finset I → ℝ
abbrev Law (I G : Type*) := Test I G → ℝ

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m d : ℕ} {j : I} {f : G → G → G} {i : G × G → I} {P : G × G → Matching I G}
  {eval : Law I G} {c : ℝ}

def average (S : Finset (G×G)) (child : G×G → Law I G) : Law I G :=
  fun pay => (∑ p ∈ S, child p pay) / S.card

inductive Sampling (x : I → G) (Z : Finset I) (m : ℕ) :
    Matching I G → Finset I → ℕ → Law I G → ℝ → Prop
  | done {M : Matching I G} {X : Finset I} (a : Held x Z m M X) :
      Sampling x Z m M X 0 (fun pay => pay M X) 0
  | next {M : Matching I G} {X : Finset I} {j : I} {f : G → G → G}
      {i : G × G → I} {P : G × G → Matching I G} {d : ℕ}
      {child : G×G → Law I G} {c : G×G → ℝ}
      (a : Held x Z m M X) (b : Pickup x Z M X j f i P)
      (pos : 0 < (choices x Z M j f).card)
      (step : ∀ p ∈ choices x Z M j f, Sampling x Z m (P p) (insert (i p) X) d
        (child p) (c p)) :
      Sampling x Z m M X (d+1) (average (choices x Z M j f) child)
        (Retry.mean (events M) (choices x Z M j f) 1
          (fun p => charge M x p + c p))

theorem sampling [Fintype I] (a : Held x Z m M X) (size : Fintype.card I = Fintype.card G)
    (small : 16*m ≤ Z.card) (room : X.card+d ≤ m) :
    ∃ eval c, Sampling x Z m M X d eval c := by
  induction d generalizing M X with
  | zero => exact ⟨_,_,.done a⟩
  | succ d ih =>
    obtain ⟨j,f,i,P,b⟩ := a.pickup size (by omega)
    have pos : 0 < (choices x Z M j f).card := by
      rw [choices,Trade.count a.ok b.pair (show eligible Z M ⊆ M.used from inter_subset_right),a.holes]
      exact Nat.mul_pos (by omega) (a.many size small (by omega)).1
    have each (p : G × G) : ∃ eval c, p ∈ choices x Z M j f →
        Sampling x Z m (P p) (insert (i p) X) d eval c := by
      by_cases hp : p ∈ choices x Z M j f
      · obtain ⟨next,card⟩ := b.child a hp
        obtain ⟨eval,c,proof⟩ := ih next (by omega)
        exact ⟨eval,c,fun _ => proof⟩
      exact ⟨fun _ => 0,0,fun h => False.elim (hp h)⟩
    choose child c step using each
    exact ⟨_,_,.next a b pos step⟩

namespace Sampling

theorem mono (run : Sampling x Z m M X d eval c) {u v : Test I G}
    (le : ∀ N Y, Held x Z m N Y → Y.card = X.card+d → u N Y ≤ v N Y) :
    eval u ≤ eval v := by
  induction run with
  | done a => exact le _ _ a rfl
  | next a b pos step ih =>
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro p hp
    apply ih p hp
    intro N Y next card
    have eq := (b.child a hp).2
    exact le N Y next (by omega)

theorem const (run : Sampling x Z m M X d eval c) (u : ℝ) :
    eval (fun _ _ => u) = u := by
  induction run with
  | done => rfl
  | next a b pos step ih =>
    rw [average,sum_congr rfl ih,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _
      (Nat.cast_pos.mpr pos).ne']

theorem add (run : Sampling x Z m M X d eval c) (u v : Test I G) :
    eval (fun N Y => u N Y + v N Y) = eval u + eval v := by
  induction run with
  | done => rfl
  | next a b pos step ih =>
    unfold average
    rw [sum_congr rfl ih,sum_add_distrib,add_div]

theorem sum {J : Type*} (run : Sampling x Z m M X d eval c) (T : Finset J) (u : J → Test I G) :
    eval (fun N Y => ∑ j ∈ T, u j N Y) = ∑ j ∈ T, eval (u j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using run.const 0
  | @insert j T out ih =>
    simp only [sum_insert out]
    rw [run.add,ih]

theorem cost [Fintype I] (run : Sampling x Z m M X d eval c)
    (size : Fintype.card I = Fintype.card G) (mp : 0 < m) (small : 16*m ≤ Z.card) :
    c * (m*Z.card:ℕ) ≤ 2*(Fintype.card G:ℝ)^2*d := by
  induction run with
  | done => simp
  | @next M X j f i P d child c a b pos step ih =>
    let T := choices x Z M j f
    have lim := Retry.scaled pos (events M) 1 (fun p => (charge M x p:ℝ)) ih
    have price : Retry.mean (events M) T 1 (fun p => charge M x p) * (m*Z.card:ℕ) ≤
        2*(Fintype.card G:ℝ)^2 := by
      obtain ⟨many,le⟩ := a.many size small mp
      have work := Trade.retry_mean a.ok b.pair (show eligible Z M ⊆ M.used from inter_subset_right) j
      rw [a.holes] at work
      apply (mul_le_mul_of_nonneg_right work (Nat.cast_nonneg (m*Z.card))).trans
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      push_cast
      have lower : (Z.card:ℝ) ≤ 2*(eligible Z M).card := by exact_mod_cast le
      linarith only [mul_le_mul_of_nonneg_left lower
        (show 0 ≤ (Fintype.card G:ℝ)^2*m by positivity)]
    apply lim.trans
    rw [Nat.cast_succ,mul_add,mul_one,add_comm]
    exact add_le_add le_rfl price

end Sampling
end ModularGame.Support
