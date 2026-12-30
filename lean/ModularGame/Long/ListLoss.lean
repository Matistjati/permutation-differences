import ModularGame.Long.ListMix

/-!
# Discards for exceptional old displacements and unused destinations
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Long.ListWalk
open Samples

variable {G α β : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {σ : Equiv.Perm G} {x : α → G} {g : β → ℕ → G}
  {W U : Finset G} {j r Q : ℕ}

theorem suffix_loss (R : Finset G) (σ : Equiv.Perm G) (x : α → G) (v : G) (l : ℕ → G) (e : Packet α j) (r : ℕ) :
    avg (fun h => flag (∃ i : Fin (r+1), dest σ x (h-v) e l i.val ∈ R)) ≤ ((r:ℝ)+1) * (R.card/(Fintype.card G:ℝ)) := by
  have eq (i : Fin (r+1)) : avg (fun h =>
      flag (dest σ x (h-v) e l i.val ∈ R)) = R.card/(Fintype.card G:ℝ) := by
    let P := ((Equiv.subRight v).trans
      (Equiv.ofBijective _ (bijective σ x j e))).trans (path σ l i.val)
    change avg (fun h => flag (P h ∈ R)) = _
    rw [move P (fun g => flag (g ∈ R))]
    have mask (g : G) : flag (g ∈ R) = (if g ∈ R then 1 else 0 : ℝ) := by
      by_cases hg : g ∈ R <;> simp [flag,hg]
    simp [avg,mask]
  apply (mono (fun h => union (fun i : Fin (r+1) =>
    dest σ x (h-v) e l i.val ∈ R))).trans_eq
  simp only [total,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

def rate (j r m n a : ℕ) := errorRate j m n a + ((r:ℝ)+1)*(m/(n:ℝ))

theorem dropped (W : Finset G) (σ : Equiv.Perm G) (x : α → G)
    (v : G) (l : ℕ → G) (j r : ℕ) :
    avg (fun h => avg (fun e : Packet α j => flag (¬ Live W σ x (h-v) e l r))) ≤
      rate j r W.card (Fintype.card G) (Fintype.card α) := by
  have line (h : G) (e : Packet α j) : flag (¬ Live W σ x (h-v) e l r) ≤
      flag (¬ Alive W σ x (h-v) e) +
      flag (∃ i : Fin (r+1), dest σ x (h-v) e l i.val ∈ W) := by
    unfold flag
    split_ifs <;> norm_num
    rename_i bad first rest
    exact bad ⟨first,fun i hi hit => rest ⟨⟨i,by omega⟩,hit⟩⟩
  have all := mono (fun h => mono (line h))
  simp only [Samples.add] at all
  apply all.trans
  apply add_le_add (one_loss W j σ x v)
  rw [commute]
  exact (mono (fun e => suffix_loss W σ x v l e r)).trans_eq (constant _)

def valid (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G)
    (t : G) (z : Draw α β j r) := Live W σ x t z.2.2 (g z.1) r

theorem failed_draw (W : Finset G) (σ : Equiv.Perm G) (x : α → G)
    (v : G) (g : β → ℕ → G) (j r : ℕ) :
    avg (fun h => avg (fun z : Draw α β j r => flag (¬ valid W σ x g (h-v) z))) ≤
      rate j r W.card (Fintype.card G) (Fintype.card α) := by
  rw [commute,Samples.product]
  apply le_trans _ (constant (α:=β) _).le
  apply mono
  intro b
  rw [Samples.product]
  dsimp only [valid]
  rw [constant,commute]
  exact dropped W σ x v (g b) j r

abbrev BatchDraws (α β : Type*) (U : Finset G) (Q j r : ℕ) :=
  Index U Q → Draw α β j r

def discarded (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G)
    (h : G) (z : BatchDraws α β U Q j r) :=
  ∑ i, flag (¬ valid W σ x g (h-i.1.val) (z i))

theorem loss_bound (U W : Finset G) (σ : Equiv.Perm G) (x : α → G)
    (g : β → ℕ → G) (Q j r : ℕ) :
    avg (fun h => avg (fun z : BatchDraws α β U Q j r => discarded W σ x g h z)) ≤
      (U.card*(Q:ℝ)) * rate j r W.card (Fintype.card G) (Fintype.card α) := by
  have point (h : G) (i : Index U Q) : avg (fun z : BatchDraws α β U Q j r =>
      flag (¬ valid W σ x g (h-i.1.val) (z i))) =
      avg (fun e : Draw α β j r => flag (¬ valid W σ x g (h-i.1.val) e)) :=
    single i (fun e => flag (¬ valid W σ x g (h-i.1.val) e))
  simp only [discarded,Samples.total,point]
  apply (sum_le_sum (s:=univ) (fun i : Index U Q => fun _ =>
    failed_draw W σ x i.1.val g j r)).trans_eq
  simp [Index]

end ModularGame.Long.ListWalk
