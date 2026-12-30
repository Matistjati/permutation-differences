import ModularGame.Collection

/-!
# Work and stability of collected records

Over the finite set of choices of one step, a fixed record changes
at most once per reflection. The step cost is the actual number
of reversed edges.
-/
open Finset
noncomputable section
namespace ModularGame.Many.State
open Matching Mixing

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {S : State I G} {x : I → G} {U X Y : Finset G}
  {p : G × G} {m k : ℕ}

def wrong (S : State I G) (x : I → G) (t d : G) : ℕ :=
  if S.data t d = owner S.current x (t+d) then 0 else 1

def lost (S : State I G) (x : I → G) (X : Finset G) :=
  ∑ t ∈ S.held, ∑ d ∈ X, S.wrong x t d

theorem Ready.later (a : S.Ready x U m) (hp : p ∈ S.pool U) (X : Finset G) :
    (S.next x p).lost x X = ∑ t ∈ S.held, ∑ d ∈ X, (S.next x p).wrong x t d := by
  have fresh : S.collected x p ∉ S.held := fun h => a.new hp (mem_union_right _ h)
  have exactRecord (d : G) : (S.next x p).wrong x (S.collected x p) d = 0 := by
    unfold wrong
    rw [ite_eq_left]
    · simp only [next,Function.update_self]
      rfl
  unfold lost
  change ∑ t ∈ insert (S.collected x p) S.held, _ = _
  rw [sum_insert fresh]
  simp [exactRecord]

theorem Ready.loss (a : S.Ready x U m) {t : G} (ht : t ∈ S.held) (d : G) :
    ∑ p ∈ S.pool U, (S.next x p).wrong x t d ≤
      (S.pool U).card * S.wrong x t d + Fintype.card G := by
  have one (p : G × G) (hp : p ∈ S.pool U) :
      (S.next x p).wrong x t d ≤ S.wrong x t d +
      if owner (swap S.current x p) x (t+d) ≠ owner S.current x (t+d) then 1 else 0 := by
    have ne : t ≠ S.collected x p := fun e => a.new hp (mem_union_right _ (e ▸ ht))
    simp only [wrong,next,Function.update_of_ne ne]
    split_ifs <;> first | omega | grind
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at h
  exact h.trans (Nat.add_le_add_left (stability a.ok sdiff_subset _) _)

theorem Ready.loss_sum (a : S.Ready x U m) (X : Finset G) :
    ∑ p ∈ S.pool U, (S.next x p).lost x X ≤
      (S.pool U).card * S.lost x X + S.held.card*X.card*Fintype.card G := by
  rw [sum_congr rfl (fun p hp => a.later hp X),sum_comm]
  have h := sum_le_sum (s:=S.held) (fun t ht =>
    sum_le_sum (s:=X) (fun d _ => a.loss ht d))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at h
  rw [mul_assoc S.held.card,mul_left_comm S.held.card X.card]
  apply le_trans _ h
  exact sum_le_sum fun _ _ => sum_comm.le

theorem Ready.loss_scaled (a : S.Ready x U m) (room : 2*(U.card+S.held.card) ≤ m)
    (le : S.held.card ≤ k) (X : Finset G) :
    m * (∑ p ∈ S.pool U, (S.next x p).lost x X) ≤
      (S.pool U).card * (m*S.lost x X + 2*k*X.card) := by
  apply (Nat.mul_le_mul_left m (a.loss_sum X)).trans
  have half := a.half room
  rw [a.size] at half
  have b := Nat.mul_le_mul_right (X.card*Fintype.card G) (Nat.mul_le_mul half le)
  rw [pool,choice_count]
  linarith

theorem Ready.work_sum (a : S.Ready x U m) :
    ∑ p ∈ S.pool U, (S.next x p).work ≤
      (S.pool U).card*S.work + (Fintype.card G)^2 := by
  have le : ∑ p ∈ S.pool U, (S.current.path x p.1 p.2).card ≤ (Fintype.card G)^2 := by
    rw [pool,choices,sum_product,sq]
    apply le_trans (b:=∑ _h : G, Fintype.card G)
    · apply sum_le_sum
      intro h _
      exact (sum_path_le a.ok h _ id (fun _ hs => mem_holes.mp (mem_sdiff.mp hs).1)
        (Set.injOn_id _)).trans a.ok.card_used_le
    rw [sum_const,card_univ,smul_eq_mul]
  simp only [next,sum_add_distrib,sum_const,smul_eq_mul]
  exact Nat.add_le_add_left le _

theorem Ready.work_scaled (a : S.Ready x U m) (room : 2*(U.card+S.held.card) ≤ m) :
    m * (∑ p ∈ S.pool U, (S.next x p).work) ≤
      (S.pool U).card * (m*S.work + 2*Fintype.card G) := by
  apply (Nat.mul_le_mul_left m a.work_sum).trans
  have half := a.half room
  rw [a.size] at half
  rw [pool,choice_count]
  linarith [Nat.mul_le_mul_right ((Fintype.card G)^2) half]

end ModularGame.Many.State
