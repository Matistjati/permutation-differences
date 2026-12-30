import ModularGame.Cutoff.Select
import ModularGame.Applications.Chairs

/-!
# A single retry parameter for the two constructions

The same natural number caps every exchange acquisition, stage,
correction block and complete attempt. A returned answer is always
correct. As the cutoff increases, the output laws converge with
mass tending to one and the expected charges converge. The adaptive
accounting includes the initial histogram and one additional record
per input occurrence for the conversion to chairs.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve Adaptive

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w Λ : ℕ}
  {r : Report} {E : Answers I G} {paid : ℕ → ℝ} {a : Run (Pair I G)}

/-- The existence statement uses the concrete tree. The universal
statement matches the legal choices of any given conditional process. -/
def Supplies (x : I → G) (M : Machine I G) (C : Run (Pair I G) → Prop) (B : ℝ) :=
  (∃ r E paid, M r E paid) ∧
  ∀ {r E paid}, M r E paid → ∃ b, C b ∧ Same (Sums x) ⟨E,paid⟩ b ∧
    Finishes (Sums x) b.out b.charge B

theorem fifth (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    Supplies x (fifthTree x w (w^200)) (Uniform x w (w^200)) (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) := by
  intro n w
  obtain ⟨r,E,p,run,_⟩ := fifth_law size zero
  refine ⟨⟨r,E,p,run⟩,?_⟩
  intro r E pay u
  obtain ⟨b,tree,same⟩ := uniform size u
  exact ⟨b,tree,same,same.finishes (every_fifth size x u).2.2.2.2.1⟩

theorem adaptive (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    Supplies x (selected x w (w^200)) (Chosen x w (w^200))
      (2*n*paperRate x*(w:ℝ)^5201) := by
  intro n w
  obtain ⟨r,E,p,run,_⟩ := adaptive_law size zero
  refine ⟨⟨r,E,p,run⟩,?_⟩
  intro r E pay u
  obtain ⟨b,tree,same⟩ := picked size u
  exact ⟨b,tree,same,same.finishes (every_adaptive size x u).2.2.2.2.1⟩

/-- All executions pay the scan fee. We also reserve one extra output
record per occurrence, even if the cutoff prevents completion. -/
def billed (x : I → G) (b : Run (Pair I G)) (t : ℕ) :=
  b.charge t + (((InputScan.run x).work:ℝ) + Fintype.card G)

def Printed (x : I → G) (b : Run (Pair I G)) (B : ℝ) :=
  (∀ t, 0 ≤ billed x b t) ∧ Finishes (Sums x) b.out (billed x b) B ∧
  Finishes (Chairs.Realizes x) (Outputs.transform (Chairs.place x) b.out) (billed x b) B

theorem printed (size : Fintype.card I = Fintype.card G) (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    ∀ {r E p}, selected x w (w^200) r E p →
      ∃ b, Chosen x w (w^200) b ∧ Same (Sums x) ⟨E,p⟩ b ∧
        Printed x b (3*n*paperRate x*(w:ℝ)^5201) := by
  intro n w r E p u
  obtain ⟨b,tree,same⟩ := picked size u
  have fin := same.finishes (every_adaptive size x u).2.2.2.2.1
  let c : ℝ := ((InputScan.run x).work:ℝ) + n
  have le : 2*n*paperRate x*(w:ℝ)^5201 + c ≤ 3*n*paperRate x*(w:ℝ)^5201 := by
    calc
      _ ≤ 2*n*paperRate x*(w:ℝ)^5201 + n*paperRate x*(w:ℝ)^5201 :=
        add_le_add le_rfl (scan_and_write size x)
      _ = _ := by ring
  have base : Finishes (Sums x) b.out (billed x b) (3*n*paperRate x*(w:ℝ)^5201) := by
    obtain ⟨k,lim,bound⟩ := fin.2.2
    exact ⟨fin.1,fin.2.1,k+c,lim.add_const c,(add_le_add bound le_rfl).trans le⟩
  refine ⟨_,tree,same,fun t => add_nonneg (same.nn t) (by positivity),base,?_⟩
  have other := base.transform (Q:=Chairs.Realizes x) (Chairs.place x)
    (fun _ hz => Chairs.realizes hz) 0
  simpa only [add_zero] using other

theorem ordered (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    ∃ b, Chosen x w (w^200) b ∧ Printed x b (3*n*paperRate x*(w:ℝ)^5201) := by
  intro n w
  obtain ⟨_,_,_,run⟩ := (adaptive size zero).1
  obtain ⟨b,tree,_,endpoints⟩ := printed size x run
  exact ⟨b,tree,endpoints⟩

theorem chairgame {n : ℕ} [NeZero n] {x : Fin n → ZMod n} (zero : ∑ i, x i = 0) :
    let w := scaleLog n
    ∃ b, Chosen x w (w^200) b ∧ Printed x b (3*n*paperRate x*(w:ℝ)^5201) := by
  simpa only [ZMod.card] using ordered (by rw [Fintype.card_fin,ZMod.card]) zero

end ModularGame.Cutoff
