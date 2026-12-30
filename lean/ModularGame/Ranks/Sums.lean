import ModularGame.Ranks.Partition
import ModularGame.Ranks.Wrapping

/-!
# Size and shape of sums, and convolution hypotheses for every part
-/
noncomputable section
namespace ModularGame.Ranks.Plan
open Convolution
universe v

variable {G H : Type v} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  {I : Type} [Fintype I] {h c u : ℕ} {L : Ladder G h c}
  (P : Plan L 1 u I H)

def part (i : I) := Cell P.f P.g (P.v i) (P.k i)

theorem no_repeat (i : I) : NoRepeat P.f P.g (P.k i) :=
  narrow P.level.faithful (P.width_ok i).2

include P in
theorem few : Fintype.card I ≤ u := by simpa using P.count

theorem part_size (i : I) :
    (P.part i).ncard = P.k i * Fintype.card H ∧
    0 < (P.part i).ncard ∧ u * (P.part i).ncard ≤ 4 * Fintype.card G := by
  rw [part,cell_size (P.no_repeat i)]
  exact ⟨rfl,Nat.mul_pos (P.width_ok i).1 Fintype.card_pos,by simpa using P.small i⟩

theorem pair_shape (i j : I) : Set.image2 (·+·) (P.part i) (P.part j) =
    Cell P.f P.g (P.v i+P.v j) (P.k i+P.k j-1) :=
  add_cell (P.width_ok i).1 (P.width_ok j).1

theorem triple_shape (i j k : I) :
    Set.image2 (·+·) (Set.image2 (·+·) (P.part i) (P.part j)) (P.part k) =
    Cell P.f P.g (P.v i+P.v j+P.v k) (P.k i+P.k j-1+P.k k-1) := by
  rw [P.pair_shape]
  exact add_cell (by have := (P.width_ok i).1; have := (P.width_ok j).1; omega) (P.width_ok k).1

theorem pair_budget (i j : I) :
    (u+1) * (Set.image2 (·+·) (P.part i) (P.part j)).ncard ≤ 8 * Fintype.card G ∧
    Bands L (Set.image2 (·+·) (P.part i) (P.part j)) := by
  rw [P.pair_shape]
  refine ⟨?_,P.level.bands _ _⟩
  refine le_trans (Nat.mul_le_mul_left (u+1) (cell_bound _ _ _ _)) ?_
  refine le_trans (Nat.mul_le_mul_left (u+1)
    (Nat.mul_le_mul_right (Fintype.card H) (Nat.sub_le _ _))) ?_
  rw [Nat.add_mul _ _ (Fintype.card H),Nat.mul_add]
  have := P.budget i
  have := P.budget j
  omega

theorem triple_budget (i j k : I) :
    (u+1) * (Set.image2 (·+·) (Set.image2 (·+·) (P.part i) (P.part j)) (P.part k)).ncard ≤
      12 * Fintype.card G ∧
    Bands L (Set.image2 (·+·) (Set.image2 (·+·) (P.part i) (P.part j)) (P.part k)) := by
  rw [P.triple_shape]
  refine ⟨?_,P.level.bands _ _⟩
  refine le_trans (Nat.mul_le_mul_left (u+1) (cell_bound _ _ _ _)) ?_
  have cap : P.k i+P.k j-1+P.k k-1 ≤ P.k i+P.k j+P.k k := by omega
  refine le_trans (Nat.mul_le_mul_left (u+1) (Nat.mul_le_mul_right (Fintype.card H) cap)) ?_
  rw [Nat.add_mul _ _ (Fintype.card H),Nat.add_mul _ _ (Fintype.card H),Nat.mul_add,Nat.mul_add]
  have := P.budget i
  have := P.budget j
  have := P.budget k
  omega

end ModularGame.Ranks.Plan
