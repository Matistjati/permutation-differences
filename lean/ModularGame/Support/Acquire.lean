import ModularGame.Support.Robust
import ModularGame.Support.Limit

/-!
# Cost and concentration of the pending pool

Theorems apply both to one representative of each distinct value
and to arbitrary reference populations with bounded multiplicities.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {m d n w : ℕ} {eval : Law I G} {c : ℝ}

theorem error_bound (big : n < 2^w) (lo : 16 ≤ w) (large : 32768*w ≤ d) :
    4*(n:ℝ)*Real.exp (-d/4096) ≤ 1/16 := by
  have decay : Real.exp (w + -(d:ℝ)/4096) ≤ 1/64 := by
    have low : (16:ℝ) ≤ w := by exact_mod_cast lo
    have high : 32768*(w:ℝ) ≤ d := by exact_mod_cast large
    rw [← neg_neg ((w:ℝ) + -(d:ℝ)/4096),Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith only [low,high]) (Real.add_one_le_exp _))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Few.log_envelope big)
    (show (0:ℝ) ≤ 4 by norm_num)) (Real.exp_nonneg _)).trans
  rw [Few.envelope,mul_assoc,← Real.exp_add]
  linarith

theorem Sampling.acquired (run : Sampling x Z m M ∅ d eval c)
    (size : Fintype.card I = Fintype.card G) (small : 16*m ≤ Z.card) (mp : 0 < m)
    (room : d ≤ m) (big : Fintype.card G < 2^w) (lo : 16 ≤ w) (large : 32768*w ≤ d) :
    eval (Support.failure x Z) ≤ 1/16 ∧ c*Z.card ≤ 2*(Fintype.card G:ℝ)^2 := by
  refine ⟨(run.failure size small mp).trans (error_bound big lo large),?_⟩
  have bound := run.cost size mp small
  rw [Nat.cast_mul,mul_comm (m:ℝ),← mul_assoc] at bound
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr mp)
  exact bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr room) (by positivity))

structure Acquisition (x : I → G) (Z : Finset I) (m : ℕ) (M : Matching I G) (d : ℕ)
    (eval : Law I G) (c : ℝ) : Prop where
  tree : Sampling x Z m M ∅ d eval c
  limit : ∃ sample cost, Truncated x Z m M ∅ d eval c sample cost ∧
    Tendsto cost atTop (nhds c) ∧ Tendsto (sample (fun _ _ => 1)) atTop (nhds 1) ∧
    ∀ pay, Tendsto (sample pay) atTop (nhds (eval pay))
  error : eval (Support.failure x Z) ≤ 1/16
  price : c*Z.card ≤ 2*(Fintype.card G:ℝ)^2

theorem acquire (ok : M.Valid x) (size : Fintype.card I = Fintype.card G)
    (small : 16*M.holes.card ≤ Z.card) (room : d ≤ M.holes.card)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w) (large : 32768*w ≤ d) :
    ∃ eval c, Acquisition x Z M.holes.card M d eval c := by
  have init : Held x Z M.holes.card M ∅ := ⟨ok,rfl,empty_subset _,by simp⟩
  obtain ⟨eval,c,run⟩ := sampling init size small (by simpa using room : (∅ : Finset I).card+d ≤ _)
  obtain ⟨sample,cost,cut⟩ := run.truncated
  obtain ⟨test,work⟩ := cut.tends
  have done := test (fun _ _ => 1)
  rw [run.const] at done
  obtain ⟨err,price⟩ := run.acquired size small (by omega) room big lo large
  exact ⟨eval,c,run,⟨sample,cost,cut,work,done,test⟩,err,price⟩

omit [Fintype G] [AddCommGroup G] in
theorem representatives (x : I → G) :
    ∃ Z : Finset I, Z.image x = univ.image x ∧ Set.InjOn x ↑Z ∧ Z.card = (univ.image x).card := by
  classical
  by_cases ne : Nonempty I
  · let f := Function.invFun x
    let S := univ.image x
    let Z := S.image f
    have hit (v : G) (hv : v ∈ S) : x (f v) = v := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact Function.invFun_eq ⟨i,rfl⟩
    have eq : Z.image x = S := by
      rw [show Z = _ from rfl,image_image]
      apply image_congr (g:=id) (fun v hv => hit v hv) |>.trans
      simp
    have inj : Set.InjOn x ↑Z := by
      intro i hi j hj same
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      rw [hit a ha,hit b hb] at same
      exact congrArg f same
    exact ⟨Z,eq,inj,(card_image_of_injOn inj).symm.trans (congrArg Finset.card eq)⟩
  have : IsEmpty I := not_nonempty_iff.mp ne
  exact ⟨∅,by simp,by simp,by simp⟩

end ModularGame.Support
