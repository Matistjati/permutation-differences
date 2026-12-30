import ModularGame.TradeCost

/-!
# Multiplicities during the correction phase

U is the original set of occurrences. S contains the indices currently
assigned, possibly including extra copies. The eligible set consists
of all assigned occurrences of values in excess.
-/
open Finset
noncomputable section
namespace ModularGame.Retire
open Few

variable {G I : Type*} [DecidableEq G] [Fintype G]
  {x : I → G} {U S A : Finset I} {n H : ℕ}

def surplus (x : I → G) (U S : Finset I) (d : G) := amount x S d - amount x U d

def excess (x : I → G) (U S : Finset I) := ∑ d, surplus x U S d

def eligible (x : I → G) (U S : Finset I) :=
  S.filter (fun i => amount x U (x i) < amount x S (x i))

def Bounded (x : I → G) (U S : Finset I) (n H : ℕ) :=
  ∀ d, n * surplus x U S d ≤ H * amount x U d

theorem mass (x : I → G) (U : Finset I) : ∑ d, amount x U d = U.card := by
  rw [show (∑ d, amount x U d) = _ from sum_card_fiberwise_eq_card_filter U univ x]
  simp

theorem excess_le (x : I → G) (U S : Finset I) : excess x U S ≤ S.card := by
  rw [← mass x S]
  exact sum_le_sum (fun _ _ => Nat.sub_le _ _)

theorem clean (h : excess x U S = 0) : ∀ d, amount x S d ≤ amount x U d := by
  intro d
  have le : surplus x U S d ≤ excess x U S :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (le.trans h.le))

omit [Fintype G] in
theorem amount_mono (x : I → G) (d : G) (sub : A ⊆ S) :
    amount x A d ≤ amount x S d := card_le_card (filter_subset_filter _ sub)

theorem shortage (x : I → G) (small : S.card < U.card) :
    ∃ j ∈ U, j ∉ S ∧ amount x S (x j) < amount x U (x j) := by
  have some : ∃ d, amount x S d < amount x U d := by
    by_contra! h
    have le := sum_le_sum (s:=univ) (fun d _ => h d)
    rw [mass,mass] at le
    exact small.not_ge le
  obtain ⟨d,lt⟩ := some
  have miss : ¬ U.filter (fun i => x i = d) ⊆ S.filter (fun i => x i = d) :=
    fun sub => lt.not_ge (card_le_card sub)
  obtain ⟨j,hj,bad⟩ := not_subset.mp miss
  obtain ⟨mem,eq⟩ := mem_filter.mp hj
  exact ⟨j,mem,fun h => bad (mem_filter.mpr ⟨h,eq⟩),by rwa [eq]⟩

theorem Bounded.many (bound : Bounded x U S n H) :
    n * excess x U S ≤ H * (eligible x U S).card := by
  let D := univ.filter (fun d => amount x U d < amount x S d)
  have sup : excess x U S = ∑ d ∈ D, surplus x U S d := by
    symm
    apply sum_subset (subset_univ _)
    intro d _ hd
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hd (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have eq : (eligible x U S).card = ∑ d ∈ D, amount x S d := by
    unfold eligible amount
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext i
    constructor
    · intro h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
    · intro h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp (mem_filter.mp h).2).2⟩
  rw [sup,eq,mul_sum,mul_sum]
  exact sum_le_sum fun d hd =>
    (bound d).trans (Nat.mul_le_mul_left _ (mem_filter.mp hd).2.le)

variable [DecidableEq I] {i j : I}

omit [Fintype G] in
theorem rotated (hi : i ∈ S) (hj : j ∉ S) (eq : A = insert j (S.erase i))
    (x : I → G) (d : G) :
    amount x A d + (if x i = d then 1 else 0) =
      amount x S d + (if x j = d then 1 else 0) := by
  have add (a : I) (ha : a ∉ S.erase i) :
      amount x (insert a (S.erase i)) d =
        amount x (S.erase i) d + (if x a = d then 1 else 0) := by
    unfold amount
    by_cases h : x a = d
    · rw [filter_insert,ite_eq_left h,ite_eq_left h,card_insert_of_notMem
        (fun hit => ha (mem_filter.mp hit).1)]
    · rw [filter_insert,ite_eq_right h,ite_eq_right h,add_zero]
  have e := add i (notMem_erase i S)
  rw [insert_erase hi] at e
  rw [eq,add j (fun h => hj (mem_erase.mp h).2),e]
  omega

theorem reduce (hi : i ∈ eligible x U S) (hj : j ∉ S)
    (deficit : amount x S (x j) < amount x U (x j))
    (eq : A = insert j (S.erase i)) (bound : Bounded x U S n H) :
    Bounded x U A n H ∧ excess x U A + 1 = excess x U S ∧ A.card = S.card := by
  obtain ⟨active,extra⟩ := mem_filter.mp hi
  have step (d : G) : surplus x U A d + (if x i = d then 1 else 0) = surplus x U S d := by
    have change := rotated active hj eq x d
    unfold surplus
    by_cases a : x i = d <;> by_cases b : x j = d
    · rw [a] at extra
      rw [b] at deficit
      omega
    · rw [a] at extra
      rw [ite_eq_left a,ite_eq_right b] at change
      rw [ite_eq_left a]
      omega
    · rw [b] at deficit
      rw [ite_eq_right a,ite_eq_left b] at change
      rw [ite_eq_right a]
      omega
    · rw [ite_eq_right a,ite_eq_right b] at change
      rw [ite_eq_right a]
      omega
  refine ⟨fun d => (Nat.mul_le_mul_left n (show surplus x U A d ≤ surplus x U S d from
    (Nat.le_add_right _ _).trans (step d).le)).trans (bound d),?_,?_⟩
  · have total := sum_congr (s₁:=univ) rfl (fun d _ => step d)
    rw [sum_add_distrib] at total
    simpa [excess] using total
  · rw [eq,card_insert_of_notMem (fun h => hj (mem_erase.mp h).2),
      card_erase_add_one active]

end ModularGame.Retire
