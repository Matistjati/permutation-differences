import ModularGame.Long.FlowSeries
import ModularGame.Long.ListRecords
import ModularGame.Long.Room

/-!
# Quadratic estimates for the joined paths
-/
open Finset
noncomputable section
namespace ModularGame.Long.Routed
open Samples Matching Flow.Split Smooth

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {x : I → G} {σ : Equiv.Perm G}
  {h : G} {X Y : Finset I} {U D : Finset G} {j F B C Q ℓ d : ℕ}
  {V : Multiset (Journey D σ)} {job : Idx V → Index U Q}
  {z : Draws ↥X U Q j} {s : G → ℕ}

theorem trail_count (V : Multiset (Journey D σ)) (w : G) :
    ((crowd (fun i => trail (pathAt V i)) w).card:ℝ) ≤ visits V w := by
  have eq : crowd (fun i => trail (pathAt V i)) w = through V w := by
    ext i
    simp [crowd,trail,through]
  rw [eq]
  exact_mod_cast through_le V w

theorem terminal (b : Paths s D U F B C σ V) :
    quad (fun w => (Append.load (base V) w:ℝ)) ≤ F*(B:ℝ) := by
  apply (shifted_pre _ σ (r:=fun w => ends V w) (fun w => Nat.cast_le.mpr (base_card V w).le)).trans
  dsimp only [energy]
  exact_mod_cast b.terminal

theorem bundle_volume (a : Copies x Y D ℓ (4*C)) (b : Paths s D U F B C σ V)
    (inj : Function.Injective job) (h : G) (z : Draws ↥X U Q j) :
    (volume (bundle V job a h z).seen:ℝ) ≤ 2*(
      energy (weights (sample U Q (touch σ (values x X) j) h) z) + F*(C:ℝ)^2) := by
  apply (volume_bound (union_count (first_count σ (values x X) h z inj) (trail_count V))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add le_rfl
  dsimp only [energy]
  exact_mod_cast b.squared

def visitsBound (m n a Q j C : ℕ) (A : ℝ) :=
  2*(8*visitBound m n a Q j A + m*Q*(C:ℝ)^2)

def Capacity (t : Params) (m n a z Q j B C : ℕ) (A : ℝ) :=
  Room t m z Q j (4*C) (visitsBound m n a Q j C A) (m*Q*(B:ℝ))

variable {H Z : Finset G} {A : ℝ} {t : Params}

theorem enough (a : Copies x Y D ℓ (4*C))
    (b : Paths (available σ (values x X) h z) D U ((U.card*Q+1)/2) B C σ V)
    (many : U.card*Q ≤ 4*V.card)
    (inj : Function.Injective job)
    (init : Low (uses U Q j σ (values x X) h) t.d z)
    (vis : energy (weights (sample U Q (touch σ (values x X) j) h) z) ≤
      8*visitBound U.card (Fintype.card G) X.card Q j A)
    (room : Capacity t H.card (Fintype.card G) X.card Z.card Q j B C A)
    (eq : H.card = U.card) : (bundle V job a h z).Enough t H Z := by
  have half : (U.card*Q+1)/2 ≤ U.card*Q := by omega
  have count : (↑((U.card*Q+1)/2:ℕ):ℝ) ≤ U.card*(Q:ℝ) := by exact_mod_cast half
  apply Room.enough room _ _ (short b a job) (first_cap init inj) (small V job a h z)
  · rw [eq]
    apply (bundle_volume a b inj h z).trans
    unfold visitsBound
    exact mul_le_mul_of_nonneg_left
      (add_le_add vis (mul_le_mul_of_nonneg_right count (by positivity))) (by norm_num)
  · rw [eq]
    exact (terminal b).trans (mul_le_mul_of_nonneg_right count (Nat.cast_nonneg _))
  · rwa [eq,index_count]
  rw [eq,index_count]
  exact b.size.trans half

end ModularGame.Long.Routed
