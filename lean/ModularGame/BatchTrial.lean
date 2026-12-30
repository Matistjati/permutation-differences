import ModularGame.Actual
import ModularGame.PathPacking

/-!
# Progress on prescribed occurrences from a successful endpoint draw

A cap on the number of paths is imposed after endpoint selection.
The update uses at most the cap times one plus the path length bound
in fresh occurrences. The gain is bounded below up to the cap.
-/
open Finset
noncomputable section
namespace ModularGame.Append
open Flow.Split

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {D T : Finset G} {σ : Equiv.Perm G}
  {R B C r b : ℕ} {P : Multiset (Journey T σ)} {t : Idx P → G} {y : Draw (Idx P) D}
  {M : Matching I G} {x : I → G} {S : Finset I}

def denominator (n B r : ℕ) := 8448 * n * (1+B) * (1+4*r)

theorem Choice.family (sub : T ⊆ D) (ext : Extends M x σ)
    (short : Short M.holes D T R B C σ P)
    (first : ∀ i, (pathAt P i).start-t i ∈ D)
    {h : G} {W V : Finset (Idx P)}
    (family : Selected M.holes (endpoint (base P) y) t (conflicts P) h W)
    (small : V ⊆ W) :
    Family (M.used.image (M.dest x)) D V (pathAt P) t
      (fun i => h-endpoint (base P) y i) (fun i => (y i).val) h C := by
  refine ⟨sub,fun i _ => first i,fun i _ => (y i).property,
    fun i _ => short.short _ (path_mem P i),fun i _ => short.simple _ (path_mem P i),
    fun i hi j hj => Choice.disjoint family i (small hi) j (small hj),?_,?_,
    fun i hi j hj => family.apart i (small hi) j (small hj),
    family.distinct.mono small,family.other.mono small,?_⟩
  · intro i hi
    rw [ext.image]
    exact mem_compl.mp (family.starts i (small hi))
  · intro i hi
    rw [ext.image]
    exact mem_compl.mp (family.partners i (small hi))
  · intro i _
    unfold endpoint base
    abel

variable [DecidableEq I] [Nonempty I]

def Advance (M : Matching I G) (x : I → G) (D : Finset G) (S : Finset I)
    (R B C r b : ℕ) :=
  ∃ (Q : Matching I G) (j : ℕ), Progress M Q x D S j (j * (4*C+1)) ∧ j ≤ b ∧
    min (M.holes.card * target M.holes D R) (denominator (Fintype.card G) B r * b)
      ≤ denominator (Fintype.card G) B r * j

theorem Choice.progress (ok : M.Valid x) (ext : Extends M x σ)
    (sub : T ⊆ D) (dis : Disjoint M.used S)
    (room : ∀ d ∈ D, b * (4*C+1) ≤ (S.filter (fun i => x i = d)).card)
    (short : Short M.holes D T R B C σ P)
    (first : ∀ i, (pathAt P i).start-t i ∈ D)
    (draw : Choice M.holes D R B r P t y) : Advance M x D S R B C r b := by
  obtain ⟨h,W,family,many⟩ := draw
  obtain ⟨V,small,sz⟩ := exists_subset_card_eq (min_le_right b W.card)
  have cap : V.card ≤ b := sz.le.trans (min_le_left _ _)
  have batch := Choice.family sub ext short first family small
  obtain ⟨Q,prog⟩ := batch.actual ok ext dis
    (fun d hd => (Nat.mul_le_mul_right _ cap).trans (room d hd))
  refine ⟨Q,V.card,prog,cap,?_⟩
  rw [sz]
  rcases le_total b W.card with early | late
  · rw [min_eq_left early]
    exact min_le_right _ _
  · rw [min_eq_right late]
    exact (min_le_left _ _).trans many

def Prepared (M : Matching I G) (x : I → G) (D T : Finset G) (S : Finset I)
    (R B C r b : ℕ) :=
  M.Valid x ∧ ∃ (σ : Equiv.Perm G), Extends M x σ ∧
  ∃ (P : Multiset (Journey T σ)) (t : Idx P → G),
    Short M.holes D T R B C σ P ∧ (∀ i, t i ∈ M.holes) ∧
    (∀ i, (pathAt P i).start-t i ∈ D) ∧
    Fintype.card (Draw (Idx P) D) ≤ 2*(successful M.holes D R B r P t).card ∧
    ∀ y ∈ successful M.holes D R B r P t,
      Choice M.holes D R B r P t y ∧ Advance M x D S R B C r b

theorem Productive.prepared (ok : M.Valid x) (ext : Extends M x σ)
    (sub : T ⊆ D) (dis : Disjoint M.used S)
    (room : ∀ d ∈ D, b * (4*C+1) ≤ (S.filter (fun i => x i = d)).card)
    (prod : Productive M.holes D T R B C r σ) :
    Prepared M x D T S R B C r b := by
  classical
  obtain ⟨P,t,short,starts,first,half⟩ := prod
  refine ⟨ok,σ,ext,P,t,short,starts,first,half,?_⟩
  intro y hy
  have choice := (mem_filter.mp hy).2
  exact ⟨choice,Choice.progress ok ext sub dis room short first choice⟩

omit [Nonempty I] in
theorem Prepared.advance (ready : Prepared M x D T S R B C r b) (dp : 0 < D.card) :
    Advance M x D S R B C r b := by
  obtain ⟨_,_,_,P,_,_,_,_,half,update⟩ := ready
  have : Nonempty ↥D := nonempty_coe_sort.mpr (card_pos.mp dp)
  have many : 0 < Fintype.card (Draw (Idx P) D) := Fintype.card_pos
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (many.trans_le half))
  exact (update y hy).2

end ModularGame.Append
