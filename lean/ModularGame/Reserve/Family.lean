import ModularGame.Reserve.Divide

/-!
# Subgroup calls with arbitrary successful returns

We fix all inputs to the calls before obtaining any answers. The proof
after the calls must work for every sequence of correct permutations.
This lets us combine the costs without assuming any particular
distribution on the subproblems' answers.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {S : Finset G}
  {T w Λ L M F : ℕ} {h : Setup x S T w Λ L M F}
  {K : AddSubgroup G}

structure Family (h : Setup x S T w Λ L M F) (K : AddSubgroup G) [Fintype K] where
  proper : K ≠ ⊤
  a : G
  V : Finset I
  y : I → G
  swap : Substitution x y (univ \ V) S (allowance F L w Λ)
  C : Finset I
  count : C.card = Fintype.card G-L
  same : ∀ i ∈ C, y i-a ∈ K
  B : Finset I
  kept : B ⊆ C
  leftover : C.card ≤ B.card + Nat.card (G ⧸ K)
  slots : ↥B ↪ ((G ⧸ K) × K)
  spare : ∀ i, (slots i).2 ≠ 0
  z : (G ⧸ K) → K → K
  balanced : ∀ q, ∑ u, z q u = 0
  labels : ∀ i : ↥B, (z (slots i).1 (slots i).2 : G) = y i-a

theorem split_family (h : Setup x S T w Λ L M F) (room : L/64 ≤ S.card)
    (focus : Concentrated x univ S L F w Λ) :
    ∃ (K : AddSubgroup G) (f : Fintype K), letI := f; Nonempty (Family h K) := by
  classical
  obtain ⟨a,K,proper,targets,V,sub,left,inside⟩ := focus
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  have enough : (univ \ V).card ≤ S.card*allowance F L w Λ := by
    rw [card_sdiff_of_subset sub]
    have copies := h.size.copies.trans (Nat.mul_le_mul_right _ room)
    omega
  obtain ⟨y,swap⟩ := distribute x enough
  obtain ⟨C,_,count⟩ := exists_subset_card_eq
    (show Fintype.card G-L ≤ (univ : Finset I).card by rw [card_univ,h.indexed]; omega)
  have incl (i : I) (_ : i ∈ C) : y i-a ∈ K := by
    by_cases inV : i ∈ univ \ V
    · exact targets _ (swap.chosen i inV)
    · rw [swap.same i inV]
      exact inside _ (by simpa using inV)
  have lt : C.card < Fintype.card G := by have := h.size.lp; have := h.size.ln; omega
  obtain ⟨B,kept,rest,f,spare⟩ := slots K lt
  obtain ⟨z,balanced,labels⟩ := pad f spare (fun i hi => incl i (kept hi))
  exact ⟨K,inferInstance,⟨⟨proper,a,V,y,swap,C,count,incl,B,kept,rest,f,spare,
    z,balanced,labels⟩⟩⟩

namespace Family
variable [Fintype K] (d : Family h K) {p t : (G ⧸ K) → Equiv.Perm K} {r : Report}

def Answers (p t : (G ⧸ K) → Equiv.Perm K) :=
  ∀ q u, d.z q u = p q u + t q u

def Returned (p t : (G ⧸ K) → Equiv.Perm K) (r : Report) :=
  ∃ (u : (G ⧸ K) → G) (M N : Matching I G) (c : ℕ) (b : Report),
    (∀ q, QuotientAddGroup.mk' K (u q) = q) ∧ M.used = d.B ∧ M.Valid d.y ∧
    (∀ i : ↥d.B, M.src i = u (d.slots i).1 - (p (d.slots i).1 (d.slots i).2).val ∧
      M.dest d.y i = u (d.slots i).1 + (t (d.slots i).1 (d.slots i).2).val + d.a) ∧
    Exec d.y M N c ∧ N.Valid d.y ∧ N.used = d.C ∧ c ≤ 2*Fintype.card G ∧
    Resolves h d.y (lifted (univ \ d.V) N) b ∧ r = b.add c

theorem respond (sums : d.Answers p t) : ∃ r, d.Returned p t r := by
  classical
  choose u hu using QuotientAddGroup.mk'_surjective K
  have eq (i : ↥d.B) : (↑(p (d.slots i).1 (d.slots i).2 +
      t (d.slots i).1 (d.slots i).2) : G) = d.y i-d.a := by rw [← sums, d.labels]
  obtain ⟨M,used,ok,left⟩ := translate hu d.slots p t eq
  have lt : d.C.card < Fintype.card G := by
    have := d.count; have := h.size.ln; have := h.size.lp; omega
  obtain ⟨N,c,run,good,endpt,cost⟩ := repair ok (used ▸ d.kept) lt d.same
  have bound : c ≤ 2*Fintype.card G := by
    refine cost.trans ?_
    have := d.leftover
    rw [used,mul_assoc,mul_comm (Nat.card K),← order_identity K]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have valid := d.swap.lift_valid good
  obtain ⟨inc,_,cnt⟩ := lift_parts N (univ \ d.V) (subset_univ _)
  have last : (lifted (univ \ d.V) N).holes.card = L := by
    rw [valid.card_holes,cnt,endpt,d.count]
    have := h.size.ln
    omega
  obtain ⟨b,solved⟩ := h.resolve d.swap valid inc last.ge (by omega)
  refine ⟨_,u,M,N,c,b,hu,used,ok,?_,run,good,endpt,bound,solved,rfl⟩
  intro i
  have term := eq i
  rw [AddSubgroup.coe_add] at term
  refine ⟨left i,?_⟩
  rw [Matching.dest,left,← sub_eq_iff_eq_add,
    show u (d.slots i).1 - (p (d.slots i).1 (d.slots i).2).val + d.y i - d.a =
      u (d.slots i).1 + (d.y i - d.a) - (p (d.slots i).1 (d.slots i).2).val by abel,
    ← term]
  abel

end Family
end ModularGame.Reserve
