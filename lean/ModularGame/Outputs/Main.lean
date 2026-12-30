import ModularGame.Outputs.Generate

/-!
# An output law at the uniform and adaptive rates

For each cutoff we now have a distribution on actual returned
permutations. It is allowed to have mass less than one. Its support
lies in the legal traces of the specified input. The output law
converges on every test and the limit has mass one.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve Adaptive

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G}
  {P : Algorithm I G} {M : Machine I G} {B : ℝ}

def Successful (x : I → G) (P : Algorithm I G) (M : Machine I G) (B : ℝ) :=
  ∃ (r : Report) (E : Answers I G) (paid : ℕ → ℝ),
    M r E paid ∧ r.Limits ∧ r.chance = 1 ∧ r.pay ≤ B ∧
    Records (Emits P r) r E paid ∧
    Finishes (fun z => Emits P r z ∧ ∀ i, x i = z.1 i + z.2 i) E paid B ∧
    ∃ (z : Pair I G) (t : ℕ),
      Emits P r z ∧ (∀ i, x i = z.1 i + z.2 i) ∧ 0 < mass (E t) z

omit [DecidableEq G] [Fintype G] [DecidableEq I] in
theorem successful (result : Result x P B) (sound : Sound x P B)
    (link : Refines P M) : Successful x P M B := by
  obtain ⟨a,b,c,cost,done,run,_,converge,ends,cap⟩ := result
  let r : Report := ⟨c,1,cost,done⟩
  have limits : r.Limits := ⟨converge,ends⟩
  obtain ⟨E,paid,process,record⟩ := link a b c cost done run
  have all := record.weaken (Q:=fun z => Emits P r z ∧ ∀ i, x i = z.1 i + z.2 i)
    (fun z hz => ⟨hz,(sound _ _ _ _ _ hz).1⟩)
  have f := all.finishes limits rfl cap
  obtain ⟨z,⟨path,output⟩,t,pos⟩ := f.exists
  exact ⟨r,E,paid,process,limits,rfl,cap,record,f,z,t,path,output,pos⟩

end ModularGame.Outputs

namespace ModularGame
open Outputs Reserve Adaptive

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G}

theorem fifth_law (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    Successful x (Fifth x w (w^200)) (fifthTree x w (w^200)) (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) := by
  have pos : 0 < scaleLog (Fintype.card G) := lt_of_lt_of_le (by decide) (log_large _)
  exact successful (fifth_abelian size zero) (fifth_all x)
    (refine_fifth size zero _ (pow_pos pos _))

theorem adaptive_law (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    Successful x (select x w (rounded n) (Fifth x w (w^200))) (selected x w (w^200))
      (2*n*paperRate x*(w:ℝ)^5201) := by
  have pos : 0 < scaleLog (Fintype.card G) := lt_of_lt_of_le (by decide) (log_large _)
  exact successful (adaptive_abelian size zero) (adaptive_all size x)
    (refine_selected size zero _ (pow_pos pos _))

theorem fifth_cyclic_law {n : ℕ} [NeZero n] {x : Fin n → ZMod n} (zero : ∑ i, x i = 0) :
    let w := scaleLog n
    Successful x (Fifth x w (w^200)) (fifthTree x w (w^200)) (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) := by
  simpa only [ZMod.card] using fifth_law (by rw [Fintype.card_fin,ZMod.card]) zero

theorem adaptive_cyclic_law {n : ℕ} [NeZero n] {x : Fin n → ZMod n} (zero : ∑ i, x i = 0) :
    let w := scaleLog n
    Successful x (select x w (rounded n) (Fifth x w (w^200))) (selected x w (w^200))
      (2*n*paperRate x*(w:ℝ)^5201) := by
  simpa only [ZMod.card] using adaptive_law (by rw [Fintype.card_fin,ZMod.card]) zero

end ModularGame
