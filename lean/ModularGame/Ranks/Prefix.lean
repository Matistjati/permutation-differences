import ModularGame.Ranks.Digit

/-!
# Lifting a cut description through one digit
-/
open Finset
noncomputable section
namespace ModularGame.Ranks
open Convolution
universe u

theorem row_compare {i k a b j : ℕ} (left : a < k) (right : b < k) :
    a+k*i < b+k*j ↔ i < j ∨ i=j ∧ a < b := by
  rcases lt_trichotomy i j with h|h|h
  · have := (row_lt left).mpr h
    omega
  · subst i
    omega
  have := (row_lt right).mpr h
  omega

variable {G K : Type u} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
  {h c d q t : ℕ} {s l i j : Fin d} {L : Ladder K h c}
  {E : Step G K d} {v x y : K} {T : Finset ℕ}

def below (L : Ladder G h c) (w : G) (a : ℕ) :=
  {z : G | (L.rank (w-z)).val < a}

theorem below_entry (small : t < Fintype.card K) :
    E.table (i,x) ∈ below (L.more E) (E.table (s,v)) (t+Fintype.card K*q) ↔
      (flip s i).val < q ∨ (flip s i).val = q ∧ x ∈ below L (center E s i v) t := by
  unfold below
  simp only [Set.mem_ofPred,subtract,Ladder.rank_entry]
  exact row_compare (L.rank _).isLt small

def cuts (s l : Fin d) (q k : ℕ) (T : Finset ℕ) :=
  ((digitCuts s q ∪ digitCuts s (q+1)).image (k*·)) ∪ T.image (· + k*l.val)

theorem cuts_count (s l : Fin d) (q k : ℕ) (T : Finset ℕ) :
    (cuts s l q k T).card ≤ 6+T.card := by
  unfold cuts
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans
    ((card_union_le _ _).trans (Nat.add_le_add (digit_count _ _) (digit_count _ _)))) card_image_le)

theorem to_digit {a b k : ℕ} (ap : a < k) (bp : b < k)
    (test : Cut (cuts s l q k T) (a+k*i.val) (b+k*j.val)) :
    ((flip s i).val < q ↔ (flip s j).val < q) ∧
    ((flip s i).val = q ↔ (flip s j).val = q) := by
  have line : Cut (digitCuts s q ∪ digitCuts s (q+1)) i.val j.val := by
    intro m hm
    rw [← row_lt (i:=i.val) ap,← row_lt (i:=j.val) bp]
    exact test _ (mem_union_left _ (mem_image_of_mem _ hm))
  have one : (flip s i).val < q ↔ (flip s j).val < q :=
    flip_test (fun _ hm => line _ (mem_union_left _ hm))
  have two : (flip s i).val < q+1 ↔ (flip s j).val < q+1 :=
    flip_test (fun _ hm => line _ (mem_union_right _ hm))
  exact ⟨one,by omega⟩

theorem lift_prefix (small : t < Fintype.card K) (target : (flip s l).val = q)
    (rule : Constant L T (below L (center E s l v) t)) :
    Constant (L.more E) (cuts s l q (Fintype.card K) T)
      (below (L.more E) (E.table (s,v)) (t+Fintype.card K*q)) := by
  intro a b
  obtain ⟨⟨i,x⟩,rfl⟩ := E.table.surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := E.table.surjective b
  rw [Ladder.rank_entry,Ladder.rank_entry,below_entry small,below_entry small]
  intro test
  obtain ⟨lt,eq⟩ := to_digit (i:=i) (j:=j) (L.rank x).isLt (L.rank y).isLt test
  by_cases a : (flip s i).val = q
  · have b := eq.mp a
    have same : i=l := flip_injective s (Fin.ext (a.trans target.symm))
    have same' : j=l := flip_injective s (Fin.ext (b.trans target.symm))
    subst i j
    have child := rule x y fun m hm => by
      have := test _ (mem_union_right _ (mem_image_of_mem _ hm))
      simpa only [add_lt_add_iff_right] using this
    rw [child]
  have b := mt eq.mpr a
  simp only [a,b,false_and,or_false,lt]

end ModularGame.Ranks
