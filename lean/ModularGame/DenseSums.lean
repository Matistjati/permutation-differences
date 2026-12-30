import ModularGame.Frequency
import ModularGame.Batch
import ModularGame.SparseCost

/-!
# Heavy sums and large fibers in the dense regime
-/
open Finset
noncomputable section
namespace ModularGame

variable {I G : Type*} [DecidableEq G]

theorem freq_support (A : Finset I) (f : I → G) :
    ∑ w ∈ A.image f, freq A f w = A.card :=
  (card_eq_sum_card_fiberwise (s := A) (f := f) (t := A.image f)
    (fun _ hi => mem_image_of_mem f hi)).symm

theorem freq_pos {A : Finset I} {f : I → G} {w : G} :
    0 < freq A f w ↔ w ∈ A.image f := by
  simp [freq, card_pos, mem_image, Finset.Nonempty]

theorem heavy_mass (A : Finset I) (f : I → G) (ne : A.Nonempty) :
    A.card ≤ 2 * ∑ w ∈ (A.image f).filter
      (fun z => A.card ≤ 2*(A.image f).card*freq A f z), freq A f w := by
  let S := A.image f
  let K := S.card
  let H := S.filter (fun z => A.card ≤ 2*K*freq A f z)
  have hk : 0 < K := card_pos.mpr (ne.image _)
  have small : 2*K*(∑ w ∈ S \ H, freq A f w) ≤ K*A.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _w ∈ S \ H, A.card := by
        apply sum_le_sum
        intro w hw
        obtain ⟨hs, hn⟩ := mem_sdiff.mp hw
        exact le_of_not_ge (fun e => hn (mem_filter.mpr ⟨hs, e⟩))
      _ ≤ ∑ _w ∈ S, A.card := sum_le_sum_of_subset sdiff_subset
      _ = K*A.card := sum_const_nat (fun _ _ => rfl)
  have low : 2*(∑ w ∈ S \ H, freq A f w) ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rwa [← mul_assoc, mul_comm K 2]
  have parts := sum_sdiff (f := freq A f) (show H ⊆ S from filter_subset _ _)
  rw [show ∑ w ∈ S, freq A f w = A.card from freq_support A f] at parts
  change A.card ≤ 2 * ∑ w ∈ H, freq A f w
  omega

namespace Dense
variable [AddCommGroup G]
  {S : Finset G} {C : Finset I} {x : I → G} {w : G}

def sums (S : Finset G) := S.offDiag.image (key id id)

def multiplicity (S : Finset G) := freq S.offDiag (key id id)

def heavy (S : Finset G) :=
  (sums S).filter (fun z => S.offDiag.card ≤ 2*(sums S).card*multiplicity S z)

def targets (S : Finset G) (C : Finset I) (x : I → G) :=
  (C ×ˢ heavy S).image (key x id)

def qualified (S : Finset G) (C : Finset I) (x : I → G) (h : G) :=
  C.filter (fun i => h-x i ∈ heavy S)

omit [DecidableEq G] [AddCommGroup G] in
theorem pair_count (S : Finset G) : S.offDiag.card = S.card * (S.card-1) := by
  rw [offDiag_card, Nat.mul_sub, mul_one]

theorem cap (S : Finset G) (w : G) : multiplicity S w ≤ S.card := by
  have he := freq_offDiag S w
  exact (le_trans (Nat.le_add_right _ _) he.le).trans (Energy.Q_le S w)

theorem sums_pos (two : 2 ≤ S.card) : 0 < (sums S).card := by
  have p : 0 < S.offDiag.card := by rw [pair_count]; exact Nat.mul_pos (by omega) (by omega)
  exact card_pos.mpr ((card_pos.mp p).image _)

theorem heavy_count (two : 2 ≤ S.card) : S.card ≤ 4*(heavy S).card := by
  have p : 0 < S.offDiag.card := by rw [pair_count]; exact Nat.mul_pos (by omega) (by omega)
  have h : S.offDiag.card ≤ 2 * ∑ w ∈ heavy S, multiplicity S w :=
    heavy_mass _ _ (card_pos.mp p)
  have upper := sum_le_card_nsmul (heavy S) (multiplicity S) S.card (fun w _ => cap S w)
  rw [smul_eq_mul] at upper
  have bound : S.card - 1 ≤ 2*(heavy S).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card by omega)
    rw [← pair_count]
    exact h.trans ((Nat.mul_le_mul_left 2 upper).trans (le_of_eq (by ring)))
  omega

theorem qualified_card (S : Finset G) (C : Finset I) (x : I → G) (h : G) :
    (qualified S C x h).card = freq (C ×ˢ heavy S) (key x id) h := by
  rw [freq, card_filter, sum_product, qualified, card_filter]
  apply sum_congr rfl
  intro i _
  have e : ∀ z, x i + z = h ↔ z = h-x i := fun z => by
    rw [eq_sub_iff_add_eq, add_comm z]
  simp only [key, id_eq, e]
  rw [sum_ite_eq' (heavy S) (h-x i) (fun _ => 1)]

theorem qualified_formula [Fintype G] (S : Finset G) (C : Finset I) (x : I → G) (h : G) :
    (qualified S C x h).card = conv (Energy.mark (heavy S)) (freq C x) h := by
  have e : freq (heavy S) id = Energy.mark (heavy S) := by
    funext z
    rw [freq, card_filter]
    simp [Energy.mark]
  rw [qualified_card, freq_swap, freq_product, e]

/-- Every maximizer of the qualification count has sufficiently many
indices even for repeated input values. -/
theorem qualified_count {h : G} (two : 2 ≤ S.card)
    (best : ∀ z, (qualified S C x z).card ≤ (qualified S C x h).card) :
    C.card * S.card ≤ 4*(targets S C x).card*(qualified S C x h).card := by
  have total : ∑ z ∈ targets S C x, (qualified S C x z).card = C.card*(heavy S).card := by
    simp only [qualified_card, targets, freq_support, card_product]
  have bound := sum_le_card_nsmul (targets S C x) (fun z => (qualified S C x z).card) _
    (fun z _ => best z)
  rw [total, smul_eq_mul] at bound
  calc
    _ ≤ C.card*(4*(heavy S).card) := Nat.mul_le_mul_left _ (heavy_count two)
    _ = 4*(C.card*(heavy S).card) := by ring
    _ ≤ 4*((targets S C x).card*(qualified S C x h).card) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

end Dense
end ModularGame
