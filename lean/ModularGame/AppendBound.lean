import ModularGame.Appending

/-!
# Distinct endpoints after an independent final label

The finite sum bounds imply that at least half the drawings meet
both targets. Cauchy--Schwarz turns the collision threshold into a
lower bound on the number of distinct endpoints.
-/
open Finset
noncomputable section
namespace ModularGame.Append
variable {J α G : Type*}

theorem markov (S : Finset α) (f : α → ℕ) {b : ℕ} (bound : ∑ i ∈ S, f i ≤ S.card*b) :
    4 * (S.filter (fun i => 4*b < f i)).card ≤ S.card := by
  let T := S.filter (fun i => 4*b < f i)
  by_cases pos : 0 < b
  · have lo : T.card * (4*b) ≤ ∑ i ∈ S, f i := by
      rw [← smul_eq_mul,← sum_const]
      exact (sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)).trans
        (sum_le_sum_of_subset (filter_subset _ _))
    apply Nat.le_of_mul_le_mul_right _ pos
    change 4*T.card*b ≤ _
    linarith
  · have empty : T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨mem,large⟩ := mem_filter.mp hi
      have small := (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) mem).trans bound
      rw [Nat.eq_zero_of_le_zero (by omega : b ≤ 0),mul_zero] at small
      omega
    change 4*T.card ≤ _
    rw [empty,card_empty,mul_zero]
    exact Nat.zero_le _

variable [DecidableEq G] [AddCommGroup G] [Fintype J] [DecidableEq J]
  {D H : Finset G} {E : Finset (J × J)} {u : J → G} {B K : ℕ}

def goodDraws (H D : Finset G) (u : J → G) (E : Finset (J × J)) (B K : ℕ) :=
  univ.filter (fun x : Draw J D =>
    collision u x ≤ 4*(Fintype.card J*(1+B)) ∧ D.card * score H u E x ≤ 4*(E.card*K))

theorem success (pos : 0 < D.card) (cap : ∀ v, load u v ≤ B)
    (test : limit H D K) (ne : ∀ e ∈ E, e.1 ≠ e.2) :
    Fintype.card (Draw J D) ≤ 2*(goodDraws H D u E B K).card := by
  let S := (univ : Finset (Draw J D))
  let a := Fintype.card J*(1+B)
  let b := E.card*K
  let A := S.filter (fun x => 4*a < collision u x)
  let B' := S.filter (fun x => 4*b < D.card * score H u E x)
  let W := goodDraws H D u E B K
  have one : 4*A.card ≤ S.card :=
    markov S (collision u) (by unfold S a; rw [card_univ]; exact collision_sum pos cap)
  have two : 4*B'.card ≤ S.card :=
    markov S (fun x => D.card * score H u E x)
      (by unfold S b; rw [card_univ,← mul_sum]; exact score_sum test ne u)
  have cover : S ⊆ W ∪ (A ∪ B') := by
    intro x h
    by_cases fst : 4*a < collision u x
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,fst⟩))
    by_cases snd : 4*b < D.card * score H u E x
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,snd⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨h,not_lt.mp fst,not_lt.mp snd⟩)
  have cov := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le A B') W.card))
  have card : S.card = Fintype.card (Draw J D) := card_univ
  change _ ≤ 2*W.card
  omega

def support (f : J → G) := univ.image f

omit [DecidableEq J] [AddCommGroup G] in
theorem fiber_sum (f : J → G) (g : G → ℕ) :
    ∑ i, g (f i) = ∑ v ∈ support f, load f v * g v := by
  have e := sum_fiberwise_eq_sum_filter univ (support f) f (fun i => g (f i))
  have all : univ.filter (fun i => f i ∈ support f) = univ :=
    filter_true_of_mem (fun i hi => mem_image_of_mem _ hi)
  rw [all] at e
  rw [← e]
  apply sum_congr rfl
  intro v _
  rw [sum_congr rfl (g:=fun _ => g v) (fun i hi => congrArg g (mem_filter.mp hi).2),
    sum_const,smul_eq_mul]
  rfl

omit [DecidableEq J] in
theorem collision_sq (u : J → G) (x : Draw J D) :
    collision u x = ∑ v ∈ support (endpoint u x), load (endpoint u x) v ^ 2 := by
  unfold collision
  simp only [sum_boole,Nat.cast_id]
  exact (fiber_sum (endpoint u x) (load (endpoint u x))).trans
    (sum_congr rfl fun v _ => (sq _).symm)

omit [DecidableEq J] in
theorem support_size {x : Draw J D}
    (good : collision u x ≤ 4*(Fintype.card J*(1+B))) :
    Fintype.card J ≤ 4*(1+B)*(support (endpoint u x)).card := by
  let f := endpoint u x
  have mass : ∑ v ∈ support f, load f v = Fintype.card J := by
    simpa using (fiber_sum f (fun _ => 1)).symm
  have sq := sum_mul_sq_le_sq_mul_sq (support f) (load f) (fun _ => 1)
  simp only [mul_one,mass,one_pow,sum_const,smul_eq_mul] at sq
  rw [collision_sq] at good
  by_cases pos : 0 < Fintype.card J
  · apply Nat.le_of_mul_le_mul_left _ pos
    have e := Nat.mul_le_mul_right (support f).card good
    unfold f at *
    linarith
  · omega

end ModularGame.Append
