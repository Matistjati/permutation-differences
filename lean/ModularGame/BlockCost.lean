import ModularGame.BlockPeak

/-!
# Average insertion work in a prepared block

At any later step in the same block the unused pairs of holes and
the remaining indices are subsets of the original choices. A fixed
reflection and first hole can arise in at most the initial peak
number of ways.
-/
open Finset
noncomputable section
namespace ModularGame.Block
open Energy Few Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G]
  {x : I → G} {X Y : Finset I} {H P : Finset G} {n m w r : ℕ}

def key (x : I → G) (p : I × G × G) := (x p.1 + p.2.1 + p.2.2,p.2.1)

theorem ways (small : Y ⊆ X) (sub : P ⊆ H) (x : I → G) (v : G × G) :
    freq (Y ×ˢ P.offDiag) (key x) v ≤ D H X x (v.1-v.2) := by
  rw [D_eq]
  apply card_le_card_of_injOn (fun p => (p.2.2,p.1))
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    obtain ⟨yi,pair⟩ := mem_product.mp mem
    have pt := (mem_offDiag.mp pair).2.1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨sub pt,small yi⟩,?_⟩
    rw [← eq]
    change p.2.2 + x p.1 = x p.1 + p.2.1 + p.2.2 - p.2.1
    abel
  · intro a ha b hb eq
    have e : key x a = key x b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact Prod.ext (Prod.mk.inj eq).2 (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj eq).1)

variable [Fintype G] {M : Matching I G}

theorem toll_sum (ok : M.Valid x) (small : Y ⊆ X) (sub : P ⊆ H)
    (free : P ⊆ M.holes) (peak : Good x X H (Fintype.card G) m w r) :
    ∑ p ∈ Y ×ˢ P.offDiag, M.toll x p.1 p.2 ≤ 64*w*r*m^2*Fintype.card G := by
  let V := (univ : Finset G) ×ˢ M.holes
  let C := Y ×ˢ P.offDiag
  let work (v : G × G) := (M.path x v.1 v.2).card
  have maps (p : I × G × G) (hp : p ∈ C) : key x p ∈ V :=
    mem_product.mpr ⟨mem_univ _,free (mem_offDiag.mp (mem_product.mp hp).2).1⟩
  have eq : ∑ p ∈ C, M.toll x p.1 p.2 = ∑ v ∈ V, freq C (key x) v * work v := by
    simpa only [sum_const,smul_eq_mul,freq,work,key,toll] using (sum_fiberwise_of_maps_to' maps work).symm
  have budget : ∑ v ∈ V, work v ≤ Fintype.card G * Fintype.card G := by
    rw [sum_product]
    simpa only [smul_eq_mul,card_univ] using sum_le_card_nsmul univ
      (fun h => ∑ s ∈ M.holes, work (h,s)) (Fintype.card G) (fun h _ =>
        (sum_path_le ok h M.holes id (fun _ hs => mem_holes.mp hs)
          (Set.injOn_id _)).trans ok.card_used_le)
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=G))
  rw [mul_sum]
  apply le_trans (b:=∑ v ∈ V, 64*w*r*m^2 * work v)
  · apply sum_le_sum
    intro v _
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left _ (ways small sub x v)).trans (peak _))
  · rw [← mul_sum]
    exact (Nat.mul_le_mul_left _ budget).trans (le_of_eq (by ring))

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem pairs (large : 4 ≤ m) (half : m ≤ 2*P.card) : m^2 ≤ 8*P.offDiag.card := by
  have e := Nat.pow_le_pow_left half 2
  have h := Nat.mul_le_mul_right P.card (show 2 ≤ P.card by omega)
  rw [offDiag_card]
  rw [mul_pow,sq P.card] at e
  omega

theorem cheap (ok : M.Valid x) (small : Y ⊆ X) (sub : P ⊆ H)
    (free : P ⊆ M.holes) (peak : Good x X H (Fintype.card G) m w r)
    (large : 4 ≤ m) (half : m ≤ 2*P.card) (pos : 0 < Y.card) :
    ∃ i ∈ Y, ∃ p ∈ P.offDiag, M.toll x i p * Y.card ≤ 512*Fintype.card G*w*r := by
  have pc := pairs large half
  have mp : 0 < m^2 := pow_pos (by omega : 0 < m) 2
  have ne : (Y ×ˢ P.offDiag).Nonempty :=
    card_pos.mp (by rw [card_product]; exact Nat.mul_pos pos (by omega))
  obtain ⟨p,hp,best⟩ := exists_min_image _ (fun p => M.toll x p.1 p.2) ne
  obtain ⟨yi,pair⟩ := mem_product.mp hp
  refine ⟨p.1,yi,p.2,pair,?_⟩
  apply Nat.le_of_mul_le_mul_right _ mp
  have avg := (sum_le_sum best).trans (toll_sum ok small sub free peak)
  rw [sum_const,smul_eq_mul,card_product] at avg
  have le := Nat.mul_le_mul_left (M.toll x p.1 p.2 * Y.card) pc
  linarith

end ModularGame.Block
