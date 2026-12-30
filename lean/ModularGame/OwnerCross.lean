import ModularGame.OwnerEnergy

/-!
# Expected cross terms during collection

Conditioning on any current valid matching gives the pointwise
first-moment bound for each new row. The previous row sum is
arbitrary and can depend on the complete previous history.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching Mixing

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {M : Matching I G} {x : I → G} {P X Y : Finset G}
  {f : G → G → G} {k Δ : ℕ}

theorem shift_draw (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : P ⊆ M.holes) (Y : Finset G) (a d : G) :
    ∑ p ∈ choices P, (if d ∈ shift Y (record M x f p a) then 1 else 0) ≤
      Y.card * (2*M.holes.card) := by
  let S (y : G) := (choices P).filter (fun p => record M x f p a = some (d-y))
  have inside : (choices P).filter (fun p => d ∈ shift Y (record M x f p a)) ⊆
      Y.biUnion S := by
    intro p hp
    obtain ⟨mem,hit⟩ := mem_filter.mp hp
    obtain ⟨y,hy,eq⟩ := shift_mem.mp hit
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem,eq⟩⟩
  rw [sum_boole,Nat.cast_id]
  refine (card_le_card inside).trans (card_biUnion_le.trans ?_)
  simpa only [smul_eq_mul] using sum_le_card_nsmul Y (fun y => (S y).card)
    (2*M.holes.card) (fun y _ => point ok pair sub a (d-y))

theorem row_draw (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : P ⊆ M.holes) (X Y : Finset G) (d : G) :
    ∑ p ∈ choices P, row X Y (record M x f p) d ≤
      X.card * Y.card * (2*M.holes.card) := by
  unfold row
  rw [sum_comm,mul_assoc]
  simpa only [smul_eq_mul] using sum_le_card_nsmul X (fun a =>
    ∑ p ∈ choices P, (if d ∈ shift Y (record M x f p a) then 1 else 0))
    _ (fun a _ => shift_draw ok pair sub Y a d)

def cross (F B : G → ℕ) := ∑ d, F d * B d

def energy (F : G → ℕ) := ∑ d, F d^2

theorem row_cross (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : P ⊆ M.holes) (X Y : Finset G) (F : G → ℕ) :
    ∑ p ∈ choices P, cross F (row X Y (record M x f p)) ≤
      (∑ d, F d) * (X.card * Y.card * (2*M.holes.card)) := by
  unfold cross
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun d _ => by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (row_draw ok pair sub X Y d)

omit [AddCommGroup G] [DecidableEq G] in
theorem energy_add (F B : G → ℕ) :
    energy (F+B) = energy F + 2*cross F B + energy B := by
  unfold energy cross
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by rw [Pi.add_apply]; ring

theorem step_energy (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : P ⊆ M.holes) (half : M.holes.card ≤ 2*P.card) (sparse : Sparse Y Δ)
    {F : G → ℕ} (size : ∑ d, F d ≤ k*(X.card*Y.card)) :
    Fintype.card G * (∑ p ∈ choices P, energy (F + row X Y (record M x f p))) ≤
      (choices P).card * (Fintype.card G * (energy F + X.card*(Y.card+X.card*Δ)) +
        8*k*(X.card*Y.card)^2) := by
  have within := sum_le_card_nsmul (choices P) (fun p => energy (row X Y (record M x f p)))
    _ (fun p hp => row_energy
      (owner_sep (swap_valid ok (choice_subset sub hp)) (hole f p)) sparse X)
  rw [smul_eq_mul] at within
  have between := (row_cross ok pair sub X Y F).trans (Nat.mul_le_mul size
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 half)))
  simp only [energy_add,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
  have total := Nat.add_le_add (Nat.mul_le_mul_left 2 between) within
  have h := Nat.mul_le_mul_left (Fintype.card G) total
  rw [choice_count] at h ⊢
  linarith

end ModularGame.Many
