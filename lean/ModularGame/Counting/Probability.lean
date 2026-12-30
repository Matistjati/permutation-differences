import ModularGame.Counting.Mean

/-!
# Maximum output probability of the ordered-pair rule

Multiply the conditional probabilities of the successive chosen
ordered pairs. The theorem permits any fixed order of the first
n−1 distinct occurrences and any completion preserving the sources.
-/
open Finset
noncomputable section
namespace ModularGame.Counting

variable {I G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {x : I → G} {L : List I} {P : List (G × G)}

def likelihood (x : I → G) : List I → List (G × G) → ℝ
  | [], [] => 1
  | _::L, p::P => if p ∈ (run x L P).holes.offDiag then
      likelihood x L P / (run x L P).holes.offDiag.card else 0
  | _, _ => 0

theorem equiprobable (nd : L.Nodup) (h : P ∈ histories x L) :
    likelihood x L P = ((histories x L).card:ℝ)⁻¹ := by
  induction L generalizing P with
  | nil =>
    have : P = [] := by simpa [histories] using h
    simp [this,likelihood,histories]
  | cons i L ih =>
    obtain ⟨p,Q,rfl,old,hp⟩ := history_cons h
    have nd' := (List.nodup_cons.mp nd).2
    have eq := children_count nd' old
    have inj : Function.Injective (fun q : G × G => q :: Q) :=
      fun _ _ e => (List.cons.inj e).1
    rw [children,card_image_of_injective _ inj] at eq
    rw [likelihood,ite_eq_left hp,ih nd' old,step_count x i nd',eq,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv,Nat.cast_mul]

theorem event_mass {A : Finset (List (G × G))} (sub : A ⊆ histories x L)
    (nd : L.Nodup) (len : L.length = Fintype.card G-1) :
    ∑ P ∈ A, likelihood x L P =
      A.card / ((Fintype.card G).factorial*(Fintype.card G-1).factorial:ℝ) := by
  rw [sum_congr rfl (fun P hp => equiprobable nd (sub hp)),sum_const,nsmul_eq_mul,
    terminal_count x nd len,Nat.cast_mul,div_eq_mul_inv]

theorem mass_one (x : I → G) (nd : L.Nodup) (len : L.length = Fintype.card G-1) :
    ∑ P ∈ histories x L, likelihood x L P = 1 := by
  rw [event_mass Subset.rfl nd len,terminal_count x nd len,Nat.cast_mul]
  exact div_self (by positivity)

theorem output_probability {A : Finset (List (G × G))} {f : I → G}
    (nd : L.Nodup) (len : L.length = Fintype.card G-1)
    (sub : A ⊆ fiber x L f) :
    ∑ P ∈ A, likelihood x L P ≤ (lower (Fintype.card G))⁻¹ := by
  have bound := (card_le_card sub).trans (fiber_bound nd x f)
  rw [len] at bound
  rw [event_mass (sub.trans (fun _ hp => (mem_fiber.mp hp).1)) nd len,lower,inv_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have p := Fintype.card_pos (α:=G)
  simpa only [Nat.cast_pow,Nat.cast_sub p,Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr bound

end ModularGame.Counting
