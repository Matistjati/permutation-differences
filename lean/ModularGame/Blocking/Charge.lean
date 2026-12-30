import ModularGame.Blocking.Output

/-!
# Explicit work and storage bounds

Charge two global scans of stored arcs, the local phase charges and
augmentations in the run, the extraction charge, and a final traversal
of the simplified walks. The search storage is the table of directed
slots. Output data are charged separately through their visit count.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {j b c t goal : ℕ} {f : Arc G → ℕ}

namespace Data
def factor (N : Data G) := (N.D.card+2)^2
def budget (N : Data G) := 320*(Fintype.card G+N.F*N.C)*N.factor

omit [AddCommGroup G] [DecidableEq G] in
theorem factor_pos (N : Data G) : 0 < N.factor := by unfold factor; positivity

omit [AddCommGroup G] [DecidableEq G] in
theorem global_le (N : Data G) : N.allCap ≤ 3*Fintype.card G*N.factor := by
  unfold allCap factor
  rw [mul_comm 3,mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

omit [AddCommGroup G] [DecidableEq G] in
theorem startup_le (N : Data G) (fp : 0 < N.F) : N.startup ≤ 13*N.F*N.factor := by
  have hp := Nat.le_mul_of_pos_right N.F N.factor_pos
  unfold startup phaseCap
  unfold factor at *
  linarith only [hp,fp]

omit [AddCommGroup G] [DecidableEq G] in
theorem work_le (N : Data G) (fp : 0 < N.F) : N.work ≤ 304*N.F*N.C*N.factor := by
  have sc := Nat.mul_le_mul_left (20*N.C) (N.startup_le fp)
  have f1 := Nat.le_mul_of_pos_right N.F N.cp
  have f2 := Nat.le_mul_of_pos_right (N.F*N.C) N.factor_pos
  have f3 := Nat.le_mul_of_pos_right (N.F*N.factor) N.cp
  have f4 := Nat.le_mul_of_pos_right N.F N.factor_pos
  have cap : N.phaseCap = N.F + 2*N.F*N.factor := by unfold phaseCap factor; ring
  unfold work unitCost horizon
  rw [cap]
  linarith only [sc,f1,f2,f3,f4]

end Data

set_option synthInstance.maxSize 512 in
def charge (N : Data G) (c b : ℕ) (Q : Multiset (Journey N.D N.σ)) :=
  2*(N.table univ).card+c+b+cost Q

theorem charged {Q : Multiset (Journey N.D N.σ)} (fp : 0 < N.F)
    (trace : Run N goal 0 (fun _ => 0) j f t c) (out : Output N f j Q b) :
    charge N c b Q ≤ N.budget := by
  have h := trace.bound (zero _)
  have g := N.storage.trans N.global_le
  have w := (trace.work (zero _)).trans (N.work_le fp)
  have units := (Nat.mul_le_mul_right N.C h.ok.value).trans
    (Nat.le_mul_of_pos_right _ N.factor_pos)
  unfold charge Data.budget
  linarith only [g,w,units,out.charge,out.total,
    Nat.zero_le (Fintype.card G*N.factor),Nat.zero_le (N.F*N.C*N.factor)]

end ModularGame.Blocking
