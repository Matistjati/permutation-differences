import ModularGame.Ranks.Prefix

/-!
# Reflected rank intervals are unions of few rank intervals
-/
open Finset
noncomputable section
namespace ModularGame.Ranks
open Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G] {h c : ℕ}

theorem prefix_cuts (L : Ladder G h c) (w : G) (a : ℕ) :
    ∃ T : Finset ℕ, T.card ≤ 6*h ∧ Constant L T (below L w a) := by
  induction L generalizing a with
  | @base G _ _ one =>
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp one.le
    exact ⟨∅,by simp,fun x y _ => by rw [Subsingleton.elim x y]⟩
  | @more G K _ _ _ _ h c d L E ih =>
    by_cases large : Fintype.card G ≤ a
    · have full (x : G) : x ∈ below (L.more E) w a := ((L.more E).rank (w-x)).isLt.trans_le large
      exact ⟨∅,by simp,fun x y _ => iff_of_true (full x) (full y)⟩
    obtain ⟨⟨s,u⟩,rfl⟩ := E.table.surjective w
    have kp : 0 < Fintype.card K := Fintype.card_pos
    have qd : a/Fintype.card K < d := (Nat.div_lt_iff_lt_mul kp).mpr (by rw [← E.card]; omega)
    have onto := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨flip_injective s,rfl⟩).2
    obtain ⟨i,hi⟩ := onto ⟨_,qd⟩
    obtain ⟨T,sz,rule⟩ := ih (center E s i u) (a%Fintype.card K)
    have target := congrArg Fin.val hi
    have child := lift_prefix (Nat.mod_lt a kp) target rule
    dsimp only at child
    rw [Nat.mod_add_div] at child
    refine ⟨_,(cuts_count _ _ _ _ _).trans ?_,child⟩
    omega

theorem reflected (L : Ladder G h c) (w : G) (a b : ℕ) :
    Pieces L ((fun x => w-x) '' interval L a b) (12*h+1) := by
  obtain ⟨T,ts,left⟩ := prefix_cuts L w a
  obtain ⟨U,us,right⟩ := prefix_cuts L w b
  have eq (x : G) : x ∈ (fun y => w-y) '' interval L a b ↔
      x ∉ below L w a ∧ x ∈ below L w b := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      change ¬ (L.rank (w-(w-y))).val < a ∧ (L.rank (w-(w-y))).val < b
      rwa [sub_sub_cancel,not_lt]
    rintro ⟨hx,hy⟩
    exact ⟨w-x,⟨le_of_not_gt hx,hy⟩,sub_sub_cancel _ _⟩
  have rule : Constant L (T ∪ U) ((fun x => w-x) '' interval L a b) := by
    intro x y he
    rw [eq,eq,left x y (fun t ht => he t (mem_union_left _ ht)),
      right x y (fun t ht => he t (mem_union_right _ ht))]
  exact rule.pieces.mono (by have := card_union_le T U; omega)

theorem reflected_log {k : ℕ} (L : Ladder G h c) (size : Fintype.card G ≤ 2^k)
    (w : G) (a b : ℕ) :
    Pieces L ((fun x => w-x) '' interval L a b) (12*k+1) :=
  (reflected L w a b).mono (by have := L.height size; omega)

end ModularGame.Ranks
