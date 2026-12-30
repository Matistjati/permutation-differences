import ModularGame.Ranks.Level

/-!
# A rank interval is a union of logarithmically many cells

The certificate is a binary concatenation. Adjacent children share
one endpoint. Its leaves are cells with unique coordinates. Each
interior endpoint of the original interval can create two new cells
per digit. A whole coset costs one cell regardless of depth.
-/
noncomputable section
namespace ModularGame.Ranks
open Convolution
universe u

variable {G K : Type u} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
  {h c d a b t : ℕ}

inductive Cover (L : Ladder G h c) : ℕ → ℕ → ℕ → Prop
  | empty {a : ℕ} : Cover L a a 0
  | cell {a b k e : ℕ} {H : Type u} [AddCommGroup H] [Fintype H] {f : H →+ G} {g v : G}
      (level : Level L f g e) (kp : 0 < k) (ke : k ≤ e)
      (ab : a < b) (cap : b ≤ Fintype.card G)
      (segment : Cell f g v k = interval L a b) : Cover L a b 1
  | join {a m b s t : ℕ} (left : Cover L a m s) (right : Cover L m b t) : Cover L a b (s+t)
  | mono {a b s t : ℕ} (part : Cover L a b s) (le : s ≤ t) : Cover L a b t

theorem Cover.ordered {L : Ladder G h c} (P : Cover L a b t) : a ≤ b := by
  induction P with
  | empty => exact le_rfl
  | cell _ _ _ ab _ _ => exact ab.le
  | join _ _ l r => exact l.trans r
  | mono _ _ ih => exact ih

theorem Cover.embed {L : Ladder K h c} (P : Cover L a b t) (E : Step G K d) (i : Fin d) :
    Cover (L.more E) (a+Fintype.card K*i.val) (b+Fintype.card K*i.val) t := by
  induction P with
  | empty => exact .empty
  | cell level kp ke ab cap seg =>
    exact .cell (level.embed E) kp ke (Nat.add_lt_add_right ab _)
      (lift_cap E i cap) (lift_interval E i cap seg)
  | join _ _ l r => exact .join l r
  | mono _ le ih => exact .mono ih le

theorem Cover.full (L : Ladder G h c) : Cover L 0 (Fintype.card G) 1 := by
  refine Cover.cell (v:=0) (Level.base L) (by decide : 0<1) le_rfl Fintype.card_pos le_rfl ?_
  rw [unit_cell]
  ext x
  simp [interval]

theorem Cover.rows (L : Ladder K h c) (E : Step G K d) {i j : ℕ} (le : i ≤ j) (endpt : j ≤ d) :
    Cover (L.more E) (Fintype.card K*i) (Fintype.card K*j) 1 := by
  rcases le.eq_or_lt with rfl|lt
  · exact .mono .empty (Nat.zero_le _)
  have size := E.card
  have cap : Fintype.card K*j ≤ Fintype.card G := by
    rw [size,Nat.mul_comm d]
    exact Nat.mul_le_mul_left _ endpt
  exact .cell (Level.top L E) (Nat.sub_pos_of_lt lt) (by omega)
    (Nat.mul_lt_mul_of_pos_left lt Fintype.card_pos) cap (top_interval L E i endpt)

end ModularGame.Ranks
