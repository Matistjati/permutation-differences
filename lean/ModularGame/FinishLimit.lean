import ModularGame.RetireLimit
import ModularGame.Retirement

/-!
# Expected correction after a padded construction

Every complete legal sequence of corrections admits restoration of
the original indices and completion. The exchange bound includes
all rejection charges. The final single insertions have a separate
pathwise bound.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Retire
open Few

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {x : I → G} {U : Finset I} {M N : Matching I G} {z : ℕ}

theorem Trades.result (run : Trades x U M N z) (ok : M.Valid x) :
    N.Valid x ∧ N.used.card = M.used.card ∧ ∀ d, amount x N.used d ≤ amount x U d := by
  induction run with
  | done h => exact ⟨ok,rfl,clean h⟩
  | next one _ ih =>
    obtain ⟨valid,count,le⟩ := ih one.valid
    exact ⟨valid,count.trans one.same,le⟩

variable [Fintype I] {D : Finset G} {B w s : ℕ} {p : Fin B → G}

theorem finish_limit {M : Matching (I ⊕ Fin B) G}
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (big : Fintype.card G < 2^w) (wp : 0 < w)
    (pad : Padded x univ D p (Fintype.card G) s)
    (ok : M.Valid (augmented x p)) (mp : 0 < M.holes.card) :
    ∃ c cost done, Limited (augmented x p) (original B univ) M c cost done ∧
      Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
      c * M.holes.card ≤ 2*(↑(Fintype.card G*(3*B+2*s):ℕ):ℝ)*w ∧
      ∀ N z, Trades (augmented x p) (original B univ) M N z →
        ∃ a b t, Completion N (augmented x p) x a b t ∧
          (∀ i, x i = a i + b i) ∧ t ≤ M.holes.card * Fintype.card G := by
  have originalSize : (original B (univ : Finset I)).card = Fintype.card G := by
    rw [original_count,card_univ,size]
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  obtain ⟨c,cost,done,plan,costLim,successLim,le⟩ :=
    retirement_limit originalSize ok mp (pad.bounded M.used) big wp
  refine ⟨c,cost,done,plan,costLim,successLim,le,?_⟩
  intro N z run
  obtain ⟨valid,count,room⟩ := run.result ok
  have same : N.holes.card = M.holes.card := by
    rw [valid.card_holes,count,ok.card_holes]
  have avail (d : G) : amount (augmented x p) N.used d ≤ amount x univ d := by
    rw [← original_amount x p univ d]
    exact room d
  obtain ⟨a,b,t,final,tail⟩ := complete size zero valid (by rwa [same]) avail
  exact ⟨a,b,t,final,final.1,by rwa [same] at tail⟩

end ModularGame.Retire
