import ModularGame.SampleLoss

/-!
# Expected number of discarded walks
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Samples

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {R : Finset G} {Q j : ℕ}

def Alive (R : Finset G) (σ : Equiv.Perm G) (x : α → G) (u : G) (e : Packet α j) :=
  Function.Injective e ∧ ¬ early R σ x u e

def survivors (σ : Equiv.Perm G) (x : α → G) (h : G) (z : Draws α R Q j) :=
  univ.filter (fun i => Alive R σ x (h-i.1.val) (z i))

def loss (σ : Equiv.Perm G) (x : α → G) (h : G) (z : Draws α R Q j) :=
  ∑ i, flag (¬ Alive R σ x (h-i.1.val) (z i))

def errorRate (j m n a : ℕ) : ℝ := ((j:ℝ)+1)^2/a + j*(m/(n:ℝ))

omit [Fintype α] [Nonempty α] [Fintype G] [DecidableEq G] in
theorem loss_eq (σ : Equiv.Perm G) (x : α → G) (h : G) (z : Draws α R Q j) :
    loss σ x h z + (survivors σ x h z).card = R.card * (Q:ℝ) := by
  let p := fun i => Alive R σ x (h-i.1.val) (z i)
  have size := card_filter_add_card_filter_not (s:=univ) p
  rw [card_univ] at size
  have eq : loss σ x h z = ((univ.filter (fun i => ¬ p i)).card:ℝ) := by
    rw [← show (∑ _i ∈ univ.filter (fun i => ¬ p i), (1:ℝ)) =
      ((univ.filter (fun i => ¬ p i)).card:ℝ) by simp,sum_filter]
    unfold loss
    exact sum_congr rfl fun i _ => by by_cases hi : p i <;> simp [flag,← show
      p i = Alive R σ x (h-i.1.val) (z i) from rfl,hi]
  rw [eq,add_comm,← Nat.cast_add]
  unfold survivors
  rw [show (univ.filter p).card + (univ.filter (fun i => ¬ p i)).card =
    Fintype.card (Index R Q) from size]
  simp [Index]

theorem one_loss (R : Finset G) (j : ℕ) (σ : Equiv.Perm G) (x : α → G) (v : G) :
    avg (fun h => avg (fun e : Packet α j => flag (¬ Alive R σ x (h-v) e))) ≤
      errorRate j R.card (Fintype.card G) (Fintype.card α) := by
  have line (e : Packet α j) (h : G) :
      flag (¬ Alive R σ x (h-v) e) ≤
        flag (¬ Function.Injective e) + flag (early R σ x (h-v) e) := by
    unfold Alive flag
    split_ifs <;> norm_num
    all_goals tauto
  rw [commute]
  apply (mono (fun e => mono (line e))).trans
  simp only [add,constant]
  have low := mono (vacancy_loss (j:=j) R σ x v)
  rw [constant] at low
  have rep := label_loss (Fin (j+1)) α
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at rep
  exact add_le_add rep low

theorem walk_loss (R : Finset G) (Q j : ℕ) (σ : Equiv.Perm G) (x : α → G) :
    avg (fun h => avg (fun z : Draws α R Q j => loss σ x h z)) ≤
      (R.card * (Q:ℝ)) * errorRate j R.card (Fintype.card G) (Fintype.card α) := by
  have point (h : G) (i : Index R Q) : avg (fun z : Draws α R Q j =>
      flag (¬ Alive R σ x (h-i.1.val) (z i))) =
      avg (fun e : Packet α j => flag (¬ Alive R σ x (h-i.1.val) e)) :=
    single i (fun e => flag (¬ Alive R σ x (h-i.1.val) e))
  simp only [loss,total,point]
  apply (sum_le_sum (s:=univ) (fun i _ => one_loss R j σ x (i : Index R Q).1.val)).trans_eq
  simp [Index]

end ModularGame.Samples
