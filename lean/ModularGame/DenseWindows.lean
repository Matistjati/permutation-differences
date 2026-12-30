import ModularGame.DenseSelect
import ModularGame.Bisection

/-!
# Dense window hypotheses and their cyclic construction
-/
open Finset
noncomputable section
namespace ModularGame.Dense

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {n L r : ℕ}

def Windows (x : I → G) (L : ℕ) : Prop :=
  ∀ (H : Finset G) (Y : Finset I), H.card = Y.card+L^2 → 0 < Y.card →
    ∃ S ⊆ H, ∃ C ⊆ Y, S.card = L^2 ∧ C.card = min Y.card (L^2) ∧
      max Y.card (L^2) * (sums S).card ≤ 12*Fintype.card G*L^2 ∧
      max Y.card (L^2) * (targets S C x).card ≤ 12*Fintype.card G*L^2

private theorem residue_bound [NeZero n] {A : Finset (ZMod n)} {a w : ℕ}
    (span : ∀ z ∈ A, ∃ j : ℕ, a ≤ j ∧ j < a+w ∧ (j : ZMod n) = z) : A.card ≤ w := by
  let f (i : ℕ) : ZMod n := ↑(a+i)
  have sub : A ⊆ (range w).image f := by
    intro z hz
    obtain ⟨j, lo, hi, rfl⟩ := span z hz
    exact mem_image.mpr ⟨j-a, mem_range.mpr (by omega), by unfold f; rw [Nat.add_sub_of_le lo]⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

theorem cyclic_support [NeZero n] {S : Finset (ZMod n)} {C : Finset I} {x : I → ZMod n}
    {a b w : ℕ} (ic : Inside C (fun i => (x i).val) a w) (ip : Inside S ZMod.val b w) :
    (sums S).card ≤ 3*w ∧ (targets S C x).card ≤ 3*w := by
  constructor
  · apply residue_bound (a := b+b)
    intro z hz
    obtain ⟨⟨s,t⟩, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨hs, ht, _⟩ := mem_offDiag.mp hp
    obtain ⟨_, _⟩ := ip s hs
    obtain ⟨_, _⟩ := ip t ht
    exact ⟨s.val+t.val, by omega, by omega, by simp [key]⟩
  · apply residue_bound (a := a+b+b)
    intro z hz
    obtain ⟨⟨i,u⟩, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨hi, hu⟩ := mem_product.mp hp
    obtain ⟨⟨s,t⟩, pair, he⟩ := mem_image.mp (mem_filter.mp hu).1
    change s+t = u at he
    obtain ⟨hs, ht, _⟩ := mem_offDiag.mp pair
    obtain ⟨_, _⟩ := ip s hs
    obtain ⟨_, _⟩ := ip t ht
    have hx : a ≤ (x i).val ∧ (x i).val < a+w := ic i hi
    exact ⟨(x i).val+s.val+t.val, by omega, by omega, by simp [key, add_assoc, he]⟩

theorem cyclic_windows [NeZero n] (x : I → ZMod n) (size : CubeScale n L) :
    Windows x L := by
  intro H Y count pos
  have hn := card_le_univ H
  rw [ZMod.card] at hn ⊢
  obtain ⟨H', sub, cnt⟩ := exists_subset_card_eq (show Y.card ≤ H.card by omega)
  have pl := size.pos
  by_cases large : L^2 ≤ Y.card
  · obtain ⟨S, hs, ps, b, ip⟩ :=
      window_exists H' ZMod.val (fun i _ => i.val_lt) cnt large (by positivity)
    obtain ⟨C, hc, cc, a, ic⟩ :=
      window_exists Y (fun i => (x i).val) (fun i _ => (x i).val_lt) rfl large (by positivity)
    obtain ⟨s,t⟩ := cyclic_support ic ip
    have narrow := (window_width (show Y.card ≤ n by omega) large (by positivity)).2.2
    have final {u : ℕ} (hu : u ≤ 3 * windowWidth n Y.card (L^2)) :
        max Y.card (L^2) * u ≤ 12*n*L^2 := by
      rw [max_eq_left large]
      calc
        _ ≤ _ := Nat.mul_le_mul_left _ hu
        _ = 3 * (Y.card * windowWidth n Y.card (L^2)) := by ring
        _ ≤ 3 * (4*n*L^2) := Nat.mul_le_mul_left _ narrow
        _ = _ := by ring
    exact ⟨S, hs.trans sub, C, hc, ps, cc.trans (min_eq_right large).symm, final s, final t⟩
  · obtain ⟨S, hs, ps⟩ := exists_subset_card_eq (show L^2 ≤ H.card by omega)
    have final (A : Finset (ZMod n)) : max Y.card (L^2) * A.card ≤ 12*n*L^2 := by
      have ha := card_le_univ A
      rw [ZMod.card] at ha
      rw [max_eq_right (by omega), mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    exact ⟨S, hs, Y, Subset.rfl, ps, (min_eq_left (by omega)).symm, final _, final _⟩

end ModularGame.Dense
