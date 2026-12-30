import ModularGame.WalkSuccess

/-!
# Relating the sampled positions of successive prefixes
-/
open Finset
noncomputable section
namespace ModularGame.Samples

variable {α G : Type*} [AddCommGroup G]
  {R : Finset G} {σ : Equiv.Perm G} {x : α → G} {u : G} {j : ℕ}

omit [AddCommGroup G] in
theorem initial_init (e : Packet α (j+1)) (i : Fin j) :
    initial e i.castSucc = initial (j:=j) (Fin.init e) i := rfl

omit [AddCommGroup G] in
theorem initial_last (e : Packet α (j+1)) :
    initial e (Fin.last j) = Fin.init e := rfl

theorem position_init (σ : Equiv.Perm G) (x : α → G) (u : G)
    (e : Packet α (j+1)) (i : Fin (j+1)) :
    position σ x u e i.castSucc = position σ x u (j:=j) (Fin.init e) i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [← Fin.succ_castSucc]
    simp only [position,Fin.cases_succ,initial_init]
    rfl

theorem position_last (σ : Equiv.Perm G) (x : α → G) (u : G)
    (e : Packet α (j+1)) :
    position σ x u e (Fin.last (j+1)) = σ.symm (endpoint σ x u j (Fin.init e)) := by
  rw [← Fin.succ_last]
  simp only [position,Fin.cases_succ,initial_last]
  rfl

theorem finish (σ : Equiv.Perm G) (x : α → G) (u : G)
    (e : Packet α j) :
    position σ x u e (Fin.last j) + x (e (Fin.last j)) = endpoint σ x u j e := by
  cases j with
  | zero => rfl
  | succ j => rw [position_last,endpoint]

theorem Alive.init {e : Packet α (j+1)} (a : Alive R σ x u e) :
    Alive R σ x u (j:=j) (Fin.init e) := by
  refine ⟨fun i k eq => Fin.castSucc_injective _ (a.1 eq),?_⟩
  rintro ⟨i,hi⟩
  exact a.2 ⟨i.castSucc,hi⟩

theorem Alive.last {e : Packet α (j+1)} (a : Alive R σ x u e) :
    endpoint σ x u j (Fin.init e) ∉ R :=
  fun hit => a.2 ⟨Fin.last j,hit⟩

theorem Alive.fresh {e : Packet α j} (a : Alive R σ x u e) (i : Fin j) :
    e i.castSucc ≠ e (Fin.last j) :=
  fun eq => (Fin.castSucc_lt_last i).ne (a.1 eq)

end ModularGame.Samples
