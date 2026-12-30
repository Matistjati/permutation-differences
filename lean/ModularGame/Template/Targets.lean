import ModularGame.Template.Parameters

/-!
# Choosing target positions

For each active value take its excess times L² positions, clipped
at F. This rule controls both ends of the packing calculation.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M : State G} {B : Finset G}

def large (P : Problem G) (M : State G) :=
  P.Y.filter (fun d => quota P M ≤ M.gap P.g d)

theorem large_mass (ok : Within P M) (alive : P.L < M.error P.g) :
    M.error P.g ≤ 2*∑ d ∈ large P M, M.gap P.g d := by
  let T := large P M
  have loss : (∑ d ∈ P.Y \ T, M.gap P.g d) ≤ P.Y.card*quota P M := by
    have le (d : G) (hd : d ∈ P.Y \ T) : M.gap P.g d ≤ quota P M := by
      obtain ⟨inY,out⟩ := mem_sdiff.mp hd
      exact le_of_not_ge (fun h => out (mem_filter.mpr ⟨inY,h⟩))
    apply (sum_le_sum le).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  have cut := Nat.mul_le_mul_right (quota P M) P.sparse
  rw [mul_assoc,mul_comm P.L] at cut
  have split : (∑ d ∈ P.Y \ T, M.gap P.g d) + (∑ d ∈ T, M.gap P.g d) = M.error P.g := by
    rw [sum_sdiff (show T ⊆ P.Y from filter_subset _ _),← ok.total]
  have := (quota_bounds alive).2.2.1
  unfold T at *
  omega

structure Targets (P : Problem G) (M : State G) (B : Finset G) : Prop where
  active : B ⊆ M.active P.g (quota P M)
  lower : M.error P.g*P.L^2 ≤ 2*P.Z*B.card
  upper : B.card ≤ M.error P.g*P.L^2

theorem targets (ok : Within P M) (alive : P.L < M.error P.g) :
    ∃ B, Targets P M B := by
  let T := large P M
  let k (d : G) := min P.F (M.gap P.g d*P.L^2)
  have choose (d : G) (hd : d ∈ T) :
      ∃ V ⊆ M.S.filter (fun v => M.label v=d), V.card=k d := by
    obtain ⟨inY,thick⟩ := mem_filter.mp hd
    have pos := (quota_bounds alive).1.trans_le thick
    have le := P.frequent d inY
    unfold State.gap at pos
    apply exists_subset_card_eq
    change k d ≤ M.count d
    unfold k
    omega
  choose! V sub count using choose
  have disj : Set.PairwiseDisjoint ↑T V := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun _ h h' =>
      ne (((mem_filter.mp (sub x hx h)).2).symm.trans (mem_filter.mp (sub y hy h')).2)
  have size : (T.biUnion V).card = ∑ d ∈ T, k d := by
    rw [card_biUnion disj]
    exact sum_congr rfl count
  refine ⟨T.biUnion V,⟨?_,?_,?_⟩⟩
  · intro v hv
    obtain ⟨d,hd,mem⟩ := mem_biUnion.mp (show v ∈ T.biUnion V from hv)
    obtain ⟨u,eq⟩ := mem_filter.mp (sub d hd mem)
    exact mem_filter.mpr ⟨u,by rw [eq]; exact (mem_filter.mp hd).2⟩
  · have one (d : G) (_ : d ∈ T) : M.gap P.g d*P.L^2 ≤ P.Z*k d := by
      unfold k
      rcases le_total P.F (M.gap P.g d*P.L^2) with le|le
      · rw [min_eq_left le,mul_comm P.Z]
        exact ok.limit d
      rw [min_eq_right le]
      exact Nat.le_mul_of_pos_left _ P.zp
    rw [size]
    have sum := sum_le_sum one
    rw [← sum_mul,← mul_sum] at sum
    exact (Nat.mul_le_mul_right _ (large_mass ok alive)).trans
      (by rw [mul_assoc,mul_assoc]; exact Nat.mul_le_mul_left _ sum)
  rw [size,State.error,sum_mul]
  exact (sum_le_sum (s:=T) fun d _ => min_le_right P.F (M.gap P.g d*P.L^2)).trans
    (sum_le_sum_of_subset (subset_univ T))

namespace Targets

theorem positive (t : Targets P M B) (alive : P.L < M.error P.g) : 0 < B.card := by
  have ep : 0 < M.error P.g := by omega
  exact Nat.pos_of_mul_pos_left ((Nat.mul_pos ep (pow_pos P.positive 2)).trans_le t.lower)

theorem enough (t : Targets P M B) (ok : Within P M) (alive : P.L < M.error P.g) :
    Fintype.card G*quota P M ≤ P.A*(P.D*B.card)*(unused M).card := by
  rw [unused_card]
  calc
    _ ≤ 2*P.D*P.L^4*quota P M := Nat.mul_le_mul_right _ P.hi
    _ = 2*P.D*P.L^3*(quota P M*P.L) := by ring
    _ ≤ 2*P.D*P.L^3*(2*M.error P.g) :=
      Nat.mul_le_mul_left _ (quota_bounds alive).2.2.1
    _ = 4*P.D*P.L*(M.error P.g*P.L^2) := by ring
    _ ≤ 4*P.D*P.L*(2*P.Z*B.card) := Nat.mul_le_mul_left _ t.lower
    _ = P.A*(P.D*B.card)*P.L := by unfold Scales.A; ring
    _ ≤ _ := Nat.mul_le_mul_left _ ok.low

theorem cap (t : Targets P M B) (ok : Within P M) (alive : P.L < M.error P.g) :
    P.D*B.card*(unused M).card ≤ P.W*quota P M*Fintype.card G := by
  rw [unused_card]
  calc
    _ ≤ P.D*(M.error P.g*P.L^2)*P.maxHoles :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ t.upper) ok.high
    _ ≤ P.D*(quota P M*P.L*P.L^2)*P.maxHoles := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (quota_bounds alive).2.1))
    _ = (2+2*P.w)*quota P M*(P.D*P.L^4) := by unfold Scales.maxHoles; ring
    _ ≤ (2+2*P.w)*quota P M*(2*Fintype.card G) := Nat.mul_le_mul_left _ P.lo
    _ = (2+2*P.w)*2*quota P M*Fintype.card G := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := P.width; omega))
end Targets

end ModularGame.Template
