import ModularGame.Long.ListRecords
import ModularGame.Long.Room

/-!
# A complete trial from the list reserves
-/
open Finset
noncomputable section
namespace ModularGame.Long.ListWalk
open Samples Matching Flow.Split Smooth

def visitsBound (m n a Q j r : ℕ) (A K : ℝ) :=
  2*(8*visitBound m n a Q j A + 8*lateBound m n Q r A K)

def Capacity (t : Params) (m n a z Q j r : ℕ) (A K : ℝ) :=
  Room t m z Q j (r+1) (visitsBound m n a Q j r A K) (8*endBound m n Q r A K)

variable {β G I H : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [DecidableEq β] {M : Matching I G} {x : I → G} {σ : Equiv.Perm G}
  {h : G} {X Y Z : Finset I} {U W : Finset G} {j r Q ℓ : ℕ}
  {B : β → Finset I} {g : β → ℕ → I} {t : Params} {A K : ℝ}
  {z : BatchDraws ↥X β U Q j r}

theorem Ready.series (ready : Ready W σ (values x X) (project x g) A K t.d h z)
    (room : Capacity t U.card (Fintype.card G) X.card (Z.image x).card Q j r A K)
    (H : Finset G) (eq : H.card = U.card) (B : β → Finset I) (ℓ : ℕ) :
    (bundle W σ x B g h z ℓ).Enough t H (Z.image x) := by
  obtain ⟨many,init,ls,vis,late,pre⟩ := ready
  rw [Fintype.card_coe] at vis
  rw [← eq] at room
  apply Room.enough room _ _ _ (cap B g ℓ init ls W) (small B g ℓ)
  · rw [eq]
    apply (bundle_volume W σ x B g h z ℓ).trans
    unfold visitsBound
    exact mul_le_mul_of_nonneg_left (add_le_add vis late) (by norm_num)
  · rw [eq]
    exact (bundle_pre W σ x B g h z ℓ).trans pre
  · rw [eq,Fintype.card_coe]
    omega
  · rw [eq,Fintype.card_coe]
    apply (card_le_univ _).trans
    simp [Index]
  intro i
  exact (short B g ℓ i).trans (by omega)

variable [Fintype β] [Nonempty β] [Nonempty I] [Nonempty ↥X]

def play (a : Lists Y B g r) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (sub : M.vacant x ⊆ W)
    (room : Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j r A K)
    (setup : Setup t M.holes (Z.image x) ℓ) :
    Spin (Progress M x ℓ t.price (ticket X Z B j)) :=
  let step (h : G) (z : BatchDraws ↥X β (M.vacant x) Q j r)
      (ready : Ready W σ (values x X) (project x g) A K t.d h z) :=
    Series.applyBatch (a.inputs s ext sub h z ℓ)
      (ready.series (by rwa [s.ok.card_vacant]) M.holes (s.ok.card_vacant).symm B ℓ) setup
  Spin.draw (fun q : G × BatchDraws ↥X β (M.vacant x) Q j r =>
    Spin.test (Ready W σ (values x X) (project x g) A K t.d q.1 q.2) (step q.1 q.2))

theorem play_lower (a : Lists Y B g r) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (sub : M.vacant x ⊆ W)
    (room : Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j r A K)
    (setup : Setup t M.holes (Z.image x) ℓ)
    (chance : avg (fun h => avg (fun z : BatchDraws ↥X β (M.vacant x) Q j r =>
      flag (¬ Ready W σ (values x X) (project x g) A K t.d h z))) ≤ 3/4) :
    9/256 ≤ (play a s ext sub room setup).mass := by
  have line : avg (fun q : G × BatchDraws ↥X β (M.vacant x) Q j r =>
      flag (¬ Ready W σ (values x X) (project x g) A K t.d q.1 q.2)) ≤ 3/4 := by
    rw [Samples.product]
    exact chance
  rw [show (9:ℝ)/256 = 9/64*(1-3/4) by norm_num]
  unfold play
  dsimp only
  apply Spin.test_lower _ (by norm_num) _ line
  intro q hq
  exact Series.batch_prob _ _ _

variable [AddCommGroup H] {φ : G →+ H} {c : H}

theorem list_batch (a : Lists Y B g r) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (sub : M.vacant x ⊆ W)
    (room : Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j r A K)
    (setup : Setup t M.holes (Z.image x) ℓ)
    (cosets : Cosets W σ (values x X) (project x g) r φ c)
    (trial : Trial M.holes.card (Fintype.card G) X.card (Fintype.card β) Q j r W.card t.d)
    (base : ∀ v, quad ((Smooth.short (law (values x X)) σ j).row v) ≤ K)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum (M.vacant x) χ‖^2 ≤ A) (ap : 0 ≤ A) :
    9/256 ≤ (play a s ext sub room setup).mass := by
  apply play_lower
  exact quotient_continuations cosets (by rwa [s.ok.card_vacant,Fintype.card_coe])
    (fun i j e => Subtype.ext (s.distinct i.property j.property e)) base flat ap

end ModularGame.Long.ListWalk
