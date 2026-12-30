import ModularGame.Convolution.Job

/-!
# Tabulated batches and the two orders of evaluation

A forward stage first transforms the old subgroups in parallel,
then applies one cyclic block for each old character. The reverse
stage applies the adjoint blocks first and the subgroup adjoints
second. Both stages tabulate the intermediate array exactly once.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution

variable {X J K A B : Type*} [Fintype J] [Fintype A]
  {p q a b w r s : ℕ}

def joinJobs (indices : A × B ≃ X) (left : J → Job K) (right : A → Job B) : Job X where
  value x := let i := indices.symm x; (right i.1).value i.2
  slots := (∑ j, (left j).slots) + ∑ i, (right i).slots
  bits := (∑ j, (left j).bits) + ∑ i, (right i).bits

theorem batch_sum {z : J → Job K} {f : J → K → ℂ}
    (h : ∀ j, Report p a w s (f j) (z j)) (le : p+a ≤ q+b) :
    (∑ j, (z j).slots) = Fintype.card J*s ∧
    (∑ j, (z j).bits) ≤ Fintype.card J*s*(2*w+1+q+b) := by
  constructor
  · simp only [(h _).slots,sum_const,card_univ,smul_eq_mul]
  have low : 2*w+1+p+a ≤ 2*w+1+q+b := by omega
  apply (sum_le_sum (s:=univ) (fun j _ =>
    (h j).volume.trans (Nat.mul_le_mul_left s low))).trans
  rw [sum_const,card_univ,smul_eq_mul,mul_assoc]

theorem join_valid {indices : A × B ≃ X} {left : J → Job K} {right : A → Job B}
    {f : J → K → ℂ} {g : A → B → ℂ} {target : X → ℂ} {bill : ℕ}
    (h₁ : ∀ j, Report p a w r (f j) (left j))
    (h₂ : ∀ i, Report q b w s (g i) (right i))
    (le : p+a ≤ q+b) (eq : ∀ i j, target (indices (i,j)) = g i j)
    (price : Fintype.card J*r+Fintype.card A*s = bill) :
    Report q b w bill target (joinJobs indices left right) := by
  obtain ⟨lx,ly⟩ := batch_sum h₁ le
  obtain ⟨rx,ry⟩ := batch_sum h₂ (show q+b ≤ q+b from le_rfl)
  constructor
  · intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := indices.surjective x
    simp only [joinJobs,Equiv.symm_apply_apply,eq,(h₂ _).exact]
  · intro x
    exact (h₂ _).box _
  · simp only [joinJobs,lx,rx,price]
  rw [← price,add_mul]
  exact Nat.add_le_add ly ry

universe u
namespace Ladder
variable {G : Type u} [AddCommGroup G] [Fintype G] {h c : ℕ}

def run (L : Ladder G h c) (w p : ℕ) : ℕ → ℕ → (G → ℂ) → Job (Dual G) := by
  induction L with
  | base _ => exact fun _ _ f => ⟨fun _ => f 0,0,0⟩
  | @more G K _ _ _ _ h c d prev E itr =>
    exact fun q a f =>
      let left := fun j => itr q a (fun x => f (E.table (j,x)))
      let right := fun χ => (E.prepare p χ).work w p (q+h*den p) (a+h*growth w)
        (fun j => (left j).value χ)
      joinJobs E.rows left right

def back (L : Ladder G h c) (w p : ℕ) : ℕ → ℕ → (Dual G → ℂ) → Job G := by
  induction L with
  | base _ => exact fun _ _ f => ⟨fun _ => f 0,0,0⟩
  | @more G K _ _ _ _ h c d prev E itr =>
    exact fun q a f =>
      let left := fun χ => (E.prepare p χ).rev.work w p q a (fun t => f (E.rows (χ,t)))
      let right := fun j => itr (q+den p) (a+growth w) (fun χ => (left χ).value j)
      joinJobs E.table left right

end Ladder
end ModularGame.Convolution
