import ModularGame.Reserve.Prices

/-!
# List lengths for every future vacancy count

The block with first coordinate i serves 2^i < m ≤ 2^(i+1).
The factor 512 in the length allows the finite spectral parameter
to be rounded to floor(n/(128 F)).
-/
open Finset
namespace ModularGame.Reserve
open Few

abbrev Idx := ℕ × ℕ
def widths (F L w : ℕ) :=
  (range w).filter (fun i => L ≤ 2^i ∧ 2^i < startHoles F L)
def cell (i : ℕ) := (range (4*2^i)).image (Prod.mk i)
def table (F L w : ℕ) := (widths F L w).biUnion cell
def lengthAt (F L i : ℕ) := (512*F) ⌈/⌉ (L*2^i)
def listLength (F L : ℕ) (u : Idx) := lengthAt F L u.1
def level (m : ℕ) := Nat.log 2 (m-1)

variable {n T w Λ L M F i j m : ℕ} {u : Idx}

theorem cell_size (i : ℕ) : (cell i).card = 4*2^i := by
  rw [cell,card_image_of_injective,card_range]
  intro j k h
  exact congrArg Prod.snd h

theorem in_cell (h : u ∈ cell i) : u.1 = i := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp h
  rfl

theorem cell_disjoint (ne : i ≠ j) : Disjoint (cell i) (cell j) :=
  disjoint_left.mpr fun _ hi hj => ne ((in_cell hi).symm.trans (in_cell hj))

theorem in_table (h : u ∈ table F L w) : u.1 ∈ widths F L w := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp h
  rwa [in_cell hu]

theorem cell_sub (hi : i ∈ widths F L w) : cell i ⊆ table F L w :=
  fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩

theorem level_bounds (hm : 1 < m) : 2^(level m) < m ∧ m ≤ 2*2^(level m) := by
  have lower := Nat.pow_log_le_self 2 (show m-1 ≠ 0 by omega)
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m-1)
  rw [pow_succ'] at upper
  unfold level
  omega

namespace Size
variable (a : Size n T w Λ L M F)
include a

theorem active (start : m ≤ startHoles F L) (more : 2*L < m) :
    level m ∈ widths F L w := by
  have lp := a.lp
  obtain ⟨lb,ub⟩ := level_bounds (show 1 < m by omega)
  have len := a.start_cap
  have log := Nat.log_lt_of_lt_pow (show m-1 ≠ 0 by omega)
    ((show m-1 ≤ n by omega).trans_lt a.big)
  exact mem_filter.mpr ⟨mem_range.mpr log,by omega⟩

theorem length_cap (hi : i ∈ widths F L w) :
    lengthAt F L i ≤ 512*spread F L := by
  have lo := (mem_filter.mp hi).2.1
  have p := a.lp
  apply (ceilDiv_le_iff_le_mul (show 0 < L*2^i by positivity)).mpr
  linarith only [a.vlo,Nat.mul_le_mul_left (L*spread F L) lo]

theorem at_cap (hu : u ∈ table F L w) : listLength F L u ≤ 512*spread F L :=
  a.length_cap (in_table hu)

theorem width_size (hi : i ∈ widths F L w) :
    4*2^i * lengthAt F L i ≤ 4096*L*spread F L := by
  have le := (mem_filter.mp hi).2.2
  have base : L*2^i ≤ 2*F :=
    (Nat.mul_le_mul_left _ le.le).trans (by rw [mul_comm]; exact a.initial_denom)
  have bound : lengthAt F L i*(L*2^i) ≤ 514*F :=
    (ceil_upper (512*F) (L*2^i)).trans (by omega)
  apply Nat.le_of_mul_le_mul_right _ a.lp
  linarith only [bound,a.vlo,Nat.zero_le F]

theorem table_size : ∑ u ∈ table F L w, listLength F L u ≤ listFee F L w := by
  have dis : (↑(widths F L w) : Set ℕ).PairwiseDisjoint cell :=
    fun _ _ _ _ ne => cell_disjoint ne
  have cap (i : ℕ) (hi : i ∈ widths F L w) :
      ∑ u ∈ cell i, listLength F L u ≤ 4096*L*spread F L := by
    have eq (u : Idx) (hu : u ∈ cell i) : listLength F L u = lengthAt F L i := by
      rw [listLength,in_cell hu]
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,cell_size]
    exact a.width_size hi
  rw [table,sum_biUnion dis]
  apply (sum_le_sum cap).trans
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ ((card_le_card (filter_subset _ _)).trans_eq (card_range _))

theorem table_work : ∑ u ∈ table F L w, (listLength F L u)^3 ≤ n := by
  have tight : 512*spread F L ≤ L := by
    have le := a.vs (j:=1) (by decide)
    rw [pow_one] at le
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by have := a.large; omega)).trans le
  have each (u : Idx) (hu : u ∈ table F L w) :
      listLength F L u ^ 3 ≤ listLength F L u * L^2 := by
    rw [pow_succ' _ 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((a.at_cap hu).trans tight) _)
  have le : listFee F L w ≤ L^2 := a.list_le.trans (by have := a.gen_le; omega)
  apply (sum_le_sum each).trans
  rw [← sum_mul]
  exact (Nat.mul_le_mul_right _ (a.table_size.trans le)).trans
    (by rw [← pow_add]; exact a.power_le le_rfl)

theorem enough (more : 2*L < m) (hu : u ∈ cell (level m)) :
    (n ⌈/⌉ (m*L)) ⌈/⌉ seed n F ≤ listLength F L u := by
  have p := a.lp
  have mp : 1 < m := by omega
  have hm := (level_bounds mp).1.le
  rw [listLength,in_cell hu,ceilDiv_le_iff_le_mul a.seed_pos,
    ceilDiv_le_iff_le_mul (Nat.mul_pos (by omega : 0 < m) p)]
  have lo : 512*F ≤ lengthAt F L (level m)*(L*2^level m) :=
    ceil_lower (by positivity) _
  apply a.seed_lo.trans
  have h : 256*F ≤ lengthAt F L (level m)*(L*m) :=
    (show 256*F ≤ 512*F by omega).trans
      (lo.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)))
  exact (Nat.mul_le_mul_right (seed n F) h).trans_eq (by ring)
end Size
end ModularGame.Reserve
