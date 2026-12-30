import ModularGame.Sampling
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Realising an incomplete list in a coset of a proper subgroup

A call has one slot per element of the subgroup. Its slot indexed by
zero is reserved to balance the sum. All nonzero slots not assigned
an input occurrence may be padded arbitrarily. Each quotient class
is served by a separate call, including possibly empty classes.
-/

open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching

variable {G I : Type*} [AddCommGroup G] [Fintype G]
  {K : AddSubgroup G} {x : I → G} {A B : Finset I} {a : G}

theorem order_identity (K : AddSubgroup G) :
    Nat.card (G ⧸ K) * Nat.card K = Fintype.card G :=
  K.card_eq_card_quotient_mul_card_addSubgroup.symm.trans Nat.card_eq_fintype_card

theorem half_order (proper : K ≠ ⊤) :
    2 * Nat.card K ≤ Fintype.card G := by
  have lt := AddSubgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [AddSubgroup.card_top,Nat.card_eq_fintype_card (α := G)] at lt
  have two : 2 ≤ Nat.card (G ⧸ K) := by
    by_contra! h
    have le := Nat.mul_le_mul_right (Nat.card K) (show Nat.card (G ⧸ K) ≤ 1 by omega)
    rw [order_identity,one_mul] at le
    omega
  exact (Nat.mul_le_mul_right (Nat.card K) two).trans_eq (order_identity K)

theorem slots (K : AddSubgroup G) [Fintype K] [Fintype (G ⧸ K)]
    (lt : A.card < Fintype.card G) :
    ∃ B ⊆ A, A.card ≤ B.card + Nat.card (G ⧸ K) ∧
      ∃ f : ↥B ↪ ((G ⧸ K) × K), ∀ i, (f i).2 ≠ 0 := by
  classical
  let T : Finset K := univ.erase 0
  have ct : T.card = Nat.card K - 1 := by
    rw [Nat.card_eq_fintype_card]
    simp [T]
  obtain ⟨B,hB,cb⟩ := exists_subset_card_eq
    (min_le_left A.card (Nat.card (G ⧸ K) * T.card))
  have cap : Nat.card (G ⧸ K) * T.card + Nat.card (G ⧸ K) = Fintype.card G := by
    have pos : 0 < Nat.card K := Nat.card_pos
    rw [ct,← Nat.mul_succ,show (Nat.card K - 1).succ = Nat.card K by omega,order_identity]
  refine ⟨B,hB,by omega,?_⟩
  have enough : Fintype.card ↥B ≤ Fintype.card ((G ⧸ K) × T) := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,
      ← Nat.card_eq_fintype_card,cb]
    exact min_le_right _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  let f : ↥B → ((G ⧸ K) × K) := fun i => ((e i).1,(e i).2.val)
  have inj : Function.Injective f := by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact e.injective (Prod.ext h₁ (Subtype.ext h₂))
  exact ⟨⟨f,inj⟩,fun i => (mem_erase.mp (e i).2.property).1⟩

omit [Fintype G] in
theorem pad {Q : Type*} [Fintype K] (f : ↥B ↪ (Q × K))
    (nz : ∀ i, (f i).2 ≠ 0) (inside : ∀ i ∈ B, x i-a ∈ K) :
    ∃ y : Q → K → K, (∀ q, ∑ h, y q h = 0) ∧
      ∀ i : ↥B, (y (f i).1 (f i).2 : G) = x i-a := by
  classical
  let d : ↥B → K := fun i => ⟨x i-a,inside i i.property⟩
  let u := Function.extend f d (fun _ => 0)
  let y (q : Q) (h : K) := u (q,h) - (if h = 0 then ∑ k : K, u (q,k) else 0)
  refine ⟨y,?_,?_⟩
  · intro q
    simp [y,sum_sub_distrib]
  · intro i
    have eq : u ((f i).1,(f i).2) = d i := f.injective.extend_apply d (fun _ => 0) i
    dsimp only [y]
    rw [eq,ite_eq_right (nz i),sub_zero]

omit [Fintype G] in
theorem lift_inj {r : (G ⧸ K) → G} (hr : ∀ q, QuotientAddGroup.mk' K (r q) = q)
    {q q' : G ⧸ K} {h h' : K} (eq : r q + h.val = r q' + h'.val) :
    q = q' ∧ h = h' := by
  have e := congrArg (QuotientAddGroup.mk' K) eq
  have e₀ (s : K) : QuotientAddGroup.mk' K s.val = 0 :=
    (QuotientAddGroup.eq_zero_iff s.val).mpr s.property
  rw [map_add,map_add,e₀,e₀,add_zero,add_zero,hr,hr] at e
  subst q'
  exact ⟨rfl,Subtype.ext (add_left_cancel eq)⟩

omit [Fintype G] in
theorem translate {r : (G ⧸ K) → G} (hr : ∀ q, QuotientAddGroup.mk' K (r q) = q)
    (f : ↥B ↪ ((G ⧸ K) × K)) (p t : (G ⧸ K) → Equiv.Perm K)
    (sum : ∀ i : ↥B, (↑(p (f i).1 (f i).2 + t (f i).1 (f i).2) : G) = x i-a) :
    ∃ M : Matching I G, M.used = B ∧ M.Valid x ∧
      ∀ i : ↥B, M.src i = r (f i).1 - (p (f i).1 (f i).2).val := by
  let src : ↥B → G := fun i => r (f i).1 - (p (f i).1 (f i).2).val
  let M : Matching I G := ⟨B,Function.extend Subtype.val src (fun _ => 0)⟩
  have left (i : ↥B) : M.src i = r (f i).1 - (p (f i).1 (f i).2).val :=
    Subtype.val_injective.extend_apply src (fun _ => 0) i
  have right (i : ↥B) : M.dest x i = r (f i).1 + (t (f i).1 (f i).2).val + a := by
    have h := sum i
    rw [AddSubgroup.coe_add] at h
    rw [dest,left,← sub_eq_iff_eq_add]
    rw [show r (f i).1 - (p (f i).1 (f i).2).val + x i - a =
           r (f i).1 + (x i - a) - (p (f i).1 (f i).2).val by abel,
      ← h]
    abel
  have inj (u : (G ⧸ K) → Equiv.Perm K) (i j : ↥B)
      (h : (f i).1 = (f j).1) (e : u (f i).1 (f i).2 = u (f j).1 (f j).2) :
      i.val = j.val := by
    rw [h] at e
    exact congrArg Subtype.val (f.injective (Prod.ext h ((u _).injective e)))
  refine ⟨M,rfl,⟨?_,?_⟩,left⟩
  · intro i hi j hj eq
    let u : ↥B := ⟨i,hi⟩
    let v : ↥B := ⟨j,hj⟩
    change M.src u = M.src v at eq
    rw [left,left,sub_eq_add_neg,sub_eq_add_neg,← AddSubgroup.coe_neg,
      ← AddSubgroup.coe_neg] at eq
    obtain ⟨e,he⟩ := lift_inj hr eq
    exact inj p u v e (neg_injective he)
  · intro i hi j hj eq
    let u : ↥B := ⟨i,hi⟩
    let v : ↥B := ⟨j,hj⟩
    change M.dest x u = M.dest x v at eq
    rw [right,right] at eq
    obtain ⟨e,he⟩ := lift_inj hr (add_right_cancel eq)
    exact inj t u v e he

variable [DecidableEq G] [DecidableEq I]

theorem repair {M : Matching I G}
    (ok : M.Valid x) (sub : M.used ⊆ A) (lt : A.card < Fintype.card G)
    (inside : ∀ i ∈ A, x i-a ∈ K) :
    ∃ (N : Matching I G) (z : ℕ), Exec x M N z ∧ N.Valid x ∧ N.used = A ∧
      z ≤ 2 * Nat.card K * (A.card - M.used.card) := by
  by_cases done : M.used = A
  · exact ⟨M,0,.nil _,ok,done,Nat.zero_le _⟩
  have sm := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,done⟩)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A \ M.used).card by
    rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp hi
  have two : 1 < M.holes.card := by rw [ok.card_holes]; omega
  have pos := pair_count_pos two
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < M.holes.offDiag.card by exact_mod_cast pos)
  have step := draw_exec ok fresh hp
  have bound : M.toll x i p ≤ 2 * Nat.card K :=
    path_cosets ok (fun j hj => inside j (sub hj)) _ _
  obtain ⟨N,z,run,good,endpt,cost⟩ :=
    repair (step.valid ok) (insert_subset mem sub) lt inside
  refine ⟨N,_,step.trans run,good,endpt,?_⟩
  have eq : A.card - M.used.card = A.card - (M.draw x i p).used.card + 1 := by
    rw [draw,extend_used,card_insert_of_notMem fresh]
    omega
  rw [eq,Nat.mul_succ]
  omega
termination_by Fintype.card G - M.used.card
decreasing_by rw [draw,extend_used,card_insert_of_notMem fresh]; omega

/-- A trace specifies all call inputs, the slots retained in the parent,
the two permutations returned by each call, and the final reflection
insertions. The caller supplies its subproblem relation, e.g. a
construction with an expected-charge certificate. -/
def CosetTrace (K : AddSubgroup G) [Fintype K] (a : G) (x : I → G) (A : Finset I)
    (call : (K → K) → Equiv.Perm K → Equiv.Perm K → Prop)
    (N : Matching I G) (z : ℕ) : Prop :=
  ∃ (B : Finset I) (f : ↥B ↪ ((G ⧸ K) × K)) (y : (G ⧸ K) → K → K)
      (p t : (G ⧸ K) → Equiv.Perm K) (r : (G ⧸ K) → G) (M : Matching I G),
    B ⊆ A ∧ A.card ≤ B.card + Nat.card (G ⧸ K) ∧ (∀ i, (f i).2 ≠ 0) ∧
    (∀ q, ∑ h, y q h = 0) ∧ (∀ i : ↥B, (y (f i).1 (f i).2 : G) = x i-a) ∧
    (∀ q, call (y q) (p q) (t q)) ∧ (∀ q h, y q h = p q h + t q h) ∧
    (∀ q, QuotientAddGroup.mk' K (r q) = q) ∧ M.used = B ∧ M.Valid x ∧
    (∀ i : ↥B, M.src i = r (f i).1 - (p (f i).1 (f i).2).val) ∧
    Exec x M N z ∧ N.Valid x ∧ N.used = A

theorem proper_coset [Fintype K] (proper : K ≠ ⊤)
    (lt : A.card < Fintype.card G) (inside : ∀ i ∈ A, x i-a ∈ K)
    {call : (K → K) → Equiv.Perm K → Equiv.Perm K → Prop}
    (solve : ∀ y : K → K, ∑ h, y h = 0 →
      ∃ p t : Equiv.Perm K, call y p t ∧ ∀ h, y h = p h + t h) :
    2 * Nat.card K ≤ Fintype.card G ∧
    Nat.card (G ⧸ K) * Nat.card K = Fintype.card G ∧
    ∃ N z, CosetTrace K a x A call N z ∧ N.Valid x ∧ N.used = A ∧
      z ≤ 2 * Fintype.card G := by
  classical
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  obtain ⟨B,hB,few,f,nz⟩ := slots K lt
  obtain ⟨y,zero,kept⟩ := pad f nz (fun i hi => inside i (hB hi))
  choose p t alg sums using fun q => solve (y q) (zero q)
  choose r hr using QuotientAddGroup.mk'_surjective K
  have eq (i : ↥B) : (↑(p (f i).1 (f i).2 + t (f i).1 (f i).2) : G) = x i-a := by
    rw [← sums,kept]
  obtain ⟨M,used,ok,left⟩ := translate hr f p t eq
  obtain ⟨N,z,run,good,done,bnd⟩ := repair ok (used ▸ hB) lt inside
  refine ⟨half_order proper,order_identity K,N,z,
    ⟨B,f,y,p,t,r,M,hB,few,nz,zero,kept,alg,sums,hr,used,ok,left,run,good,done⟩,
    good,done,bnd.trans ?_⟩
  rw [used,mul_assoc,mul_comm (Nat.card K),← order_identity K]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem coset_realization [Fintype K] (proper : K ≠ ⊤)
    (lt : A.card < Fintype.card G) (inside : ∀ i ∈ A, x i-a ∈ K) :
    ∃ N z, CosetTrace K a x A (fun _ _ _ => True) N z ∧ N.Valid x ∧
      N.used = A ∧ z ≤ 2 * Fintype.card G := by
  refine (proper_coset proper lt inside (call := fun _ _ _ => True) ?_).2.2
  intro y zero
  obtain ⟨p,t,eq⟩ := (hall rfl y).mpr zero
  exact ⟨p,t,trivial,eq⟩

end ModularGame.Reserve
