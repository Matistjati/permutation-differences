import ModularGame.OwnerCross
import ModularGame.Energy

/-!
# Sampling distinct endpoints under resource caps

Reject a tuple if its endpoint is already present or any of its
four resources is saturated. Cauchy–Schwarz bounds the first loss
directly by the full energy. The other loss uses only fibre sizes.
-/
open Finset
noncomputable section
namespace ModularGame.Many.Prune

variable {J G : Type*} [DecidableEq G] [Fintype G]
  {A C : Finset J} {R : Fin 4 → J → G} {r e : J → G}
  {B k Q W : ℕ}

def hits (A : Finset J) (e : J → G) (D : Finset G) :=
  A.filter (fun j => e j ∈ D)

omit [Fintype G] in
theorem hits_count (A : Finset J) (e : J → G) (D : Finset G) :
    (hits A e D).card = ∑ d ∈ D, freq A e d :=
  (sum_card_fiberwise_eq_card_filter A D e).symm

theorem hits_sq (A : Finset J) (e : J → G) (D : Finset G) :
    (hits A e D).card^2 ≤ D.card * energy (freq A e) := by
  have sq := sum_mul_sq_le_sq_mul_sq D (fun _ => 1) (freq A e)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at sq
  rw [hits_count]
  exact sq.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))

def full (C : Finset J) (r : J → G) (Q : ℕ) :=
  univ.filter (fun d => Q ≤ freq C r d)

theorem full_cap (C : Finset J) (r : J → G) (Q : ℕ) :
    (full C r Q).card * Q ≤ C.card := by
  have lo : ∑ _ ∈ full C r Q, Q ≤ ∑ d ∈ full C r Q, freq C r d :=
    sum_le_sum fun d hd => (mem_filter.mp hd).2
  rw [sum_const,smul_eq_mul] at lo
  exact lo.trans ((sum_le_sum_of_subset (subset_univ _)).trans (freq_sum C r).le)

theorem saturation (cap : ∀ v, freq A r v ≤ B) (C : Finset J) (Q : ℕ) :
    (hits A r (full C r Q)).card * Q ≤ C.card * B := by
  have h := sum_le_card_nsmul (full C r Q) (freq A r) B (fun v _ => cap v)
  rw [smul_eq_mul,← hits_count] at h
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (full_cap _ _ _))

def saturated (A C : Finset J) (R : Fin 4 → J → G) (Q : ℕ) [DecidableEq J] :=
  univ.biUnion (fun i => hits A (R i) (full C (R i) Q))

variable [DecidableEq J]

theorem saturated_cap (cap : ∀ i v, freq A (R i) v ≤ B) (C : Finset J) (Q : ℕ) :
    (saturated A C R Q).card * Q ≤ 4 * (C.card * B) := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  simpa only [smul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_card_nsmul univ (fun i => (hits A (R i) (full C (R i) Q)).card * Q)
      _ (fun i _ => saturation (cap i) C Q)

omit [DecidableEq J] in
theorem duplicates (qp : 0 < Q) (bound : Q*energy (freq A e) ≤ W*k*B^2)
    (tiny : 64*W*C.card ≤ k*Q) :
    8*(hits A e (C.image e)).card ≤ k*B := by
  have x := (hits_sq A e (C.image e)).trans (Nat.mul_le_mul_right _ card_image_le)
  have y := Nat.mul_le_mul_right (64*C.card) bound
  have z := Nat.mul_le_mul_right (k*B^2) tiny
  have le : (8*(hits A e (C.image e)).card)^2 ≤ (k*B)^2 := by
    apply Nat.le_of_mul_le_mul_left _ qp
    linarith only [Nat.mul_le_mul_left (64*Q) x,y,z]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) le

def next (A C : Finset J) (e : J → G) (R : Fin 4 → J → G) (Q : ℕ) :=
  A \ (hits A e (C.image e) ∪ saturated A C R Q)

theorem available (wp : 0 < W) (qp : 0 < Q) (many : k*B ≤ 2*A.card)
    (bound : Q*energy (freq A e) ≤ W*k*B^2) (cap : ∀ i v, freq A (R i) v ≤ B)
    (tiny : 64*W*C.card ≤ k*Q) :
    k*B ≤ 4*(next A C e R Q).card := by
  have d := duplicates qp bound tiny
  have sat : 8*(saturated A C R Q).card ≤ k*B := by
    have le := Nat.mul_le_mul_right C.card (show 32 ≤ 64*W by omega)
    apply Nat.le_of_mul_le_mul_right _ qp
    linarith only [Nat.mul_le_mul_right B (le.trans tiny),saturated_cap cap C Q]
  have sub : A ⊆ next A C e R Q ∪ (hits A e (C.image e) ∪ saturated A C R Q) := by
    intro j hj
    by_cases h : j ∈ hits A e (C.image e) ∪ saturated A C R Q
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩)
  have h := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  omega

structure Valid (A C : Finset J) (e : J → G) (R : Fin 4 → J → G) (Q : ℕ) : Prop where
  inside : C ⊆ A
  distinct : Set.InjOn e ↑C
  low : ∀ i v, freq C (R i) v ≤ Q

omit [Fintype G] in
theorem freq_add {j : J} (fresh : j ∉ C) (r : J → G) (v : G) :
    freq (insert j C) r v = freq C r v + if r j = v then 1 else 0 := by
  rw [freq,freq,card_filter,card_filter,sum_insert fresh,add_comm]

theorem Valid.extend (a : Valid A C e R Q) {j : J} (hj : j ∈ next A C e R Q) :
    Valid A (insert j C) e R Q ∧ j ∉ C := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hj
  have unused : e j ∉ C.image e :=
    fun h => out (mem_union_left _ (mem_filter.mpr ⟨mem,h⟩))
  have fresh : j ∉ C := fun h => unused (mem_image_of_mem e h)
  refine ⟨⟨insert_subset mem a.inside,?_,?_⟩,fresh⟩
  · intro l hl m hm eq
    rcases mem_insert.mp hl with rfl | hl' <;> rcases mem_insert.mp hm with rfl | hm'
    · rfl
    · exact (unused (mem_image.mpr ⟨m,hm',eq.symm⟩)).elim
    · exact (unused (mem_image.mpr ⟨l,hl',eq⟩)).elim
    · exact a.distinct hl' hm' eq
  · intro i v
    rw [freq_add fresh]
    split
    next eq =>
      subst v
      by_contra! h
      have sat : R i j ∈ full C (R i) Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
      exact out (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem,sat⟩⟩))
    next => exact a.low i v

theorem greedy (wp : 0 < W) (qp : 0 < Q) (kp : 0 < k) (bp : 0 < B)
    (many : k*B ≤ 2*A.card) (bound : Q*energy (freq A e) ≤ W*k*B^2)
    (cap : ∀ i v, freq A (R i) v ≤ B) {j : ℕ} (limit : ∀ i < j, 64*W*i ≤ k*Q) :
    ∃ C, Valid A C e R Q ∧ C.card = j := by
  induction j with
  | zero =>
    exact ⟨∅,⟨empty_subset _,by simp,by simp [freq]⟩,card_empty⟩
  | succ j ih =>
    obtain ⟨C,ok,eq⟩ := ih (fun i hi => limit i (by omega))
    have tiny : 64*W*C.card ≤ k*Q := by rw [eq]; exact limit _ (by omega)
    have h := available wp qp many bound cap tiny
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos kp bp).trans_le h))
    obtain ⟨valid,fresh⟩ := ok.extend hp
    exact ⟨_,valid,by rw [card_insert_of_notMem fresh,eq]⟩

theorem select (wp : 0 < W) (qp : 0 < Q) (kp : 0 < k) (bp : 0 < B)
    (many : k*B ≤ 2*A.card) (bound : Q*energy (freq A e) ≤ W*k*B^2)
    (cap : ∀ i v, freq A (R i) v ≤ B) :
    ∃ C, Valid A C e R Q ∧ k*Q ≤ 64*W*C.card := by
  let j := k*Q/(64*W)
  have lim : ∀ i < j+1, 64*W*i ≤ k*Q :=
    fun i hi => (Nat.mul_le_mul_left _ (show i ≤ j by omega)).trans (Nat.mul_div_le _ _)
  obtain ⟨C,ok,size⟩ := greedy wp qp kp bp many bound cap lim
  refine ⟨C,ok,?_⟩
  rw [size]
  exact (Nat.lt_mul_div_succ _ (by positivity)).le

end ModularGame.Many.Prune
