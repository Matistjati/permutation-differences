import ModularGame.Long.Visits

/-!
# Disjoint residues on continuations of a reflected packet

For each supplied list, sample a uniform prefix length. We may
discard a packet when any destination of the full extension is
exceptional, even after the sampled prefix. This makes the
discard predicate independent of the chosen length.
-/
open Finset
noncomputable section
namespace ModularGame.Long.ListWalk
open Samples

variable {G H α β : Type*} [AddCommGroup G] [AddCommGroup H]
  {σ : Equiv.Perm G} {x : α → G} {g : β → ℕ → G}
  {W : Finset G} {φ : G →+ H} {c : H} {t : G} {j r : ℕ}

def path (σ : Equiv.Perm G) (l : ℕ → G) : ℕ → Equiv.Perm G
  | 0 => Equiv.refl G
  | k+1 => (path σ l k).trans (σ.symm.trans (Equiv.addRight (l k)))

def offset (φ : G →+ H) (c : H) (l : ℕ → G) : ℕ → H
  | 0 => 0
  | k+1 => offset φ c l k + (φ (l k) - c)

def dest (σ : Equiv.Perm G) (x : α → G) (t : G) (e : Packet α j)
    (l : ℕ → G) (k : ℕ) := path σ l k (endpoint σ x t j e)

def Live (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (t : G) (e : Packet α j)
    (l : ℕ → G) (r : ℕ) := Alive W σ x t e ∧ ∀ k ≤ r, dest σ x t e l k ∉ W

structure Cosets (W : Finset G) (σ : Equiv.Perm G) (x : α → G) (g : β → ℕ → G)
    (r : ℕ) (φ : G →+ H) (c : H) : Prop where
  starts : ∀ a, φ (x a) = c
  regular : ∀ w ∉ W, φ w = φ (σ.symm w) + c
  separate : ∀ b, Function.Injective (fun i : Fin (r+1) => offset φ c (g b) i.val)

theorem Cosets.start (a : Cosets W σ x g r φ c) {e : Packet α j}
    (valid : Alive W σ x t e) : φ (endpoint σ x t j e) = φ t + c := by
  induction j with
  | zero => rw [endpoint,map_add,a.starts]
  | succ j ih =>
    rw [endpoint,map_add,a.starts,← a.regular _ valid.last]
    exact ih valid.init

theorem Cosets.locate (a : Cosets W σ x g r φ c) {e : Packet α j} {b : β}
    (live : Live W σ x t e (g b) r) (k : ℕ) (hk : k ≤ r) :
    φ (dest σ x t e (g b) k) = φ t + c + offset φ c (g b) k := by
  induction k with
  | zero => rw [offset,add_zero]; exact a.start live.1
  | succ k ih =>
    have step : dest σ x t e (g b) (k+1) =
        σ.symm (dest σ x t e (g b) k) + g b k := rfl
    have old := a.regular _ (live.2 k (by omega))
    rw [step,map_add,offset,← add_assoc,← ih (by omega),old]
    abel

theorem Cosets.separate_times (a : Cosets W σ x g r φ c)
    {e f : Packet α j} {b : β} (le : Live W σ x t e (g b) r)
    (lf : Live W σ x t f (g b) r) {i k : Fin (r+1)}
    (same : dest σ x t e (g b) i.val = dest σ x t f (g b) k.val) : i = k := by
  have eq := congrArg φ same
  rw [a.locate le _ (by omega),a.locate lf _ (by omega)] at eq
  exact a.separate b (add_left_cancel eq)

end ModularGame.Long.ListWalk
