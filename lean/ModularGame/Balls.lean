import ModularGame.Flow

/-!
# Growth of balls of differences

If the next layer is empty then the ball is already the whole
generated subgroup. Otherwise the newly reached point supplies a
disjoint translate of a smaller ball. This gives linear growth once
a sufficiently large seed ball has been constructed.
-/
open Finset
noncomputable section
namespace ModularGame.Flow
variable {G : Type*} [AddCommGroup G] {D S T : Finset G}
  {a b v w : G} {j k r : ℕ}

theorem Ball.mono (hv : Ball S k v) (sub : S ⊆ T) : Ball T k v := by
  induction hv with
  | zero => exact .zero
  | step _ ha hb ih => exact .step ih (sub ha) (sub hb)

theorem Ball.add (hv : Ball S k v) (hw : Ball S j w) : Ball S (k+j) (v+w) := by
  induction hw with
  | zero => simpa using hv
  | @step j w a b _ ha hb ih =>
    rw [← Nat.add_assoc,← add_assoc v]
    exact .step ih ha hb

theorem Ball.pad (hv : Ball S k v) (nonempty : S.Nonempty) (le : k ≤ j) :
    Ball S j v := by
  obtain ⟨a,ha⟩ := nonempty
  induction j,le using Nat.le_induction with
  | base => exact hv
  | succ _ _ ih => simpa using Ball.step ih ha ha

theorem Ball.single (ha : a ∈ S) (hb : b ∈ S) : Ball S 1 (a-b) := by
  simpa using Ball.step Ball.zero ha hb

variable [Fintype G]

open scoped Classical in
def ball (S : Finset G) (k : ℕ) := univ.filter (Ball S k)

open scoped Classical in
def reach (S : Finset G) := univ.filter (fun v => ∃ k, Ball S k v)

@[simp] theorem mem_ball : v ∈ ball S k ↔ Ball S k v := by simp [ball]
@[simp] theorem mem_reach : v ∈ reach S ↔ ∃ k, Ball S k v := by simp [reach]

theorem ball_mono (sub : S ⊆ T) (k : ℕ) : ball S k ⊆ ball T k :=
  fun _ h => mem_ball.mpr ((mem_ball.mp h).mono sub)

theorem ball_pad (ne : S.Nonempty) (le : k ≤ j) : ball S k ⊆ ball S j :=
  fun _ h => mem_ball.mpr ((mem_ball.mp h).pad ne le)

theorem ball_sub (S : Finset G) (k : ℕ) : ball S k ⊆ reach S :=
  fun _ h => mem_reach.mpr ⟨k,mem_ball.mp h⟩

theorem reach_mono (sub : S ⊆ T) : reach S ⊆ reach T := by
  intro v hv
  obtain ⟨k,hk⟩ := mem_reach.mp hv
  exact mem_reach.mpr ⟨k,hk.mono sub⟩

theorem reach_zero (S : Finset G) : 0 ∈ reach S := mem_reach.mpr ⟨0,.zero⟩

theorem reach_add (hv : v ∈ reach S) (hw : w ∈ reach S) : v+w ∈ reach S := by
  obtain ⟨k,hk⟩ := mem_reach.mp hv
  obtain ⟨j,hj⟩ := mem_reach.mp hw
  exact mem_reach.mpr ⟨k+j,hk.add hj⟩

theorem reach_sub (hv : v ∈ reach S) (hw : w ∈ reach S) : v-w ∈ reach S := by
  obtain ⟨k,hk⟩ := mem_reach.mp hv
  obtain ⟨j,hj⟩ := mem_reach.mp hw
  rw [sub_eq_add_neg]
  exact mem_reach.mpr ⟨k+j,hk.add hj.neg⟩

theorem reach_span (sub : S ⊆ D) (moves : ∀ a ∈ D, ∀ b ∈ D, a-b ∈ reach S) :
    reach S = reach D := by
  apply Subset.antisymm (reach_mono sub)
  intro x hx
  obtain ⟨k,hk⟩ := mem_reach.mp hx
  clear hx
  induction hk with
  | zero => exact reach_zero S
  | step _ ha hb ih => exact reach_add ih (moves _ ha _ hb)

theorem next_layer (ne : S.Nonempty) (small : (ball S k).card < (reach S).card) :
    ∃ v, Ball S (k+1) v ∧ ¬ Ball S k v := by
  by_contra! none
  apply (Nat.not_le.mpr small)
  apply card_le_card
  intro x hx
  obtain ⟨j,hj⟩ := mem_reach.mp hx
  clear hx
  apply mem_ball.mpr
  induction hj with
  | zero => exact Ball.zero.pad ne (Nat.zero_le _)
  | step _ ha hb ih => exact none _ (.step ih ha hb)

variable [DecidableEq G]

theorem growth_step (ne : S.Nonempty) (small : (ball S (k+r)).card < (reach S).card) :
    (ball S k).card + (ball S r).card ≤ (ball S (k+(2*r+1))).card := by
  obtain ⟨v,hv,far⟩ := next_layer ne small
  have dis : Disjoint (ball S k) (shift (ball S r) v) := by
    apply disjoint_left.mpr
    intro x hx hit
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hit
    have e := (mem_ball.mp hx).add (mem_ball.mp ha).neg
    rw [show (a+v)+ -a = v by abel] at e
    exact far e
  have sub : shift (ball S r) v ⊆ ball S (k+(2*r+1)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    apply mem_ball.mpr
    rw [show k+(2*r+1) = r+(k+r+1) by omega]
    exact (mem_ball.mp ha).add hv
  have size := card_le_card (union_subset (ball_pad (k:=k) ne (by omega)) sub)
  rw [card_union_of_disjoint dis,shift_card] at size
  exact size

theorem ball_growth (ne : S.Nonempty) (j r : ℕ) :
    min (reach S).card (j * (ball S r).card) ≤
      (ball S (j*(2*r+1))).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    by_cases small : (ball S (j*(2*r+1)+r)).card < (reach S).card
    · have h := growth_step ne small
      have prior := card_le_card (ball_pad ne (Nat.le_add_right (j*(2*r+1)) r))
      omega
    · have next := card_le_card (ball_pad ne
        (show j*(2*r+1)+r ≤ j*(2*r+1)+(2*r+1) by omega))
      omega

theorem span_grow (sub : S ⊆ D) (small : reach S ≠ reach D) :
    ∃ T ⊆ D, T.card ≤ S.card+2 ∧ 2*(reach S).card ≤ (reach T).card := by
  have none : ¬ ∀ a ∈ D, ∀ b ∈ D, a-b ∈ reach S := fun h => small (reach_span sub h)
  push Not at none
  obtain ⟨a,ha,b,hb,miss⟩ := none
  let T := insert a (insert b S)
  have old := reach_mono (show S ⊆ T from (subset_insert b S).trans (subset_insert a _))
  have move : a-b ∈ reach T := mem_reach.mpr ⟨1,Ball.single (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _))⟩
  have dis : Disjoint (reach S) (shift (reach S) (a-b)) := by
    apply disjoint_left.mpr
    intro x hx hit
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
    exact miss (by simpa using reach_sub hx hv)
  have new : shift (reach S) (a-b) ⊆ reach T := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact reach_add (old hv) move
  have sum := card_le_card (union_subset old new)
  rw [card_union_of_disjoint dis,shift_card] at sum
  refine ⟨T,insert_subset ha (insert_subset hb sub),?_,by omega⟩
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)

theorem span_size (D : Finset G) (j : ℕ) :
    ∃ S ⊆ D, S.card ≤ 2*j ∧ (reach S = reach D ∨ 2^j ≤ (reach S).card) := by
  induction j with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,Or.inr (by
      rw [pow_zero]; exact card_pos.mpr ⟨0,reach_zero _⟩)⟩
  | succ j ih =>
    obtain ⟨S,sub,size,large⟩ := ih
    by_cases sat : reach S = reach D
    · exact ⟨S,sub,by omega,Or.inl sat⟩
    · obtain ⟨T,ht,st,gt⟩ := span_grow sub sat
      refine ⟨T,ht,by omega,Or.inr ?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (large.resolve_left sat)).trans gt

theorem small_span (D : Finset G) {j : ℕ} (big : Fintype.card G < 2^j) :
    ∃ S ⊆ D, S.card ≤ 2*j ∧ reach S = reach D := by
  obtain ⟨S,sub,size,large⟩ := span_size D j
  exact ⟨S,sub,size,large.resolve_right (Nat.not_le.mpr ((card_le_univ _).trans_lt big))⟩

end ModularGame.Flow
