import ModularGame.Spread

/-!
# A small-difference pool of labels

The potential sums the moments over every nonzero difference. Its
one-step estimate applies to a finite distribution represented by
uniform choices with repetitions. The threshold is in integers.
-/
open Finset
noncomputable section
namespace ModularGame.Many.Spread
open Mixing

variable {G J : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {Y S : Finset G} {E : Finset J} {g : J → G} {p D C w j Q b : ℕ}

def risk (Y : Finset G) := ∑ z ∈ univ.erase 0, moment Y z

def Good (Y : Finset G) (p D C : ℕ) :=
  risk Y ≤ Fintype.card G * Real.exp (drift C p D*Y.card)

theorem initial (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G] (p D C : ℕ) :
    Good (∅ : Finset G) p D C := by
  simp [Good,risk,moment,overlap]

theorem average (limit : ∀ v, D*freq E g v ≤ C*E.card) (small : Y.card ≤ p)
    (dp : 0 < D) :
    ∑ i ∈ E, risk (insert (g i) Y) ≤ E.card * (Real.exp (drift C p D)*risk Y) := by
  unfold risk
  rw [sum_comm,mul_sum,mul_sum]
  exact sum_le_sum fun _ hz => single limit small dp (mem_erase.mp hz).1

theorem Good.draw (a : Good Y p D C) (limit : ∀ v, D*freq E g v ≤ C*E.card)
    (small : Y.card ≤ p) (dp : 0 < D) (pos : 0 < E.card)
    (fresh : ∀ i ∈ E, g i ∉ Y) :
    ∃ i ∈ E, Good (insert (g i) Y) p D C := by
  obtain ⟨i,hi,best⟩ := exists_min_image E (fun i => risk (insert (g i) Y)) (card_pos.mp pos)
  have h := (sum_le_sum best).trans (average limit small dp)
  rw [sum_const,nsmul_eq_mul] at h
  have le := le_of_mul_le_mul_left h (Nat.cast_pos.mpr pos)
  refine ⟨i,hi,le.trans ?_⟩
  rw [card_insert_of_notMem (fresh i hi),Nat.cast_succ,mul_add,mul_one,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans (le_of_eq (by ring))

def threshold (C p D w : ℕ) := (2*D*w+8*C*p^2)/D

theorem Good.spread (a : Good Y p D C) (eq : Y.card = p)
    (dp : 0 < D) (big : Fintype.card G < 2^w) :
    Sparse Y (threshold C p D w) := by
  intro z nz
  have one : moment Y z ≤ risk Y :=
    single_le_sum (f:=moment Y) (fun _ _ => (Real.exp_pos _).le) (mem_erase.mpr ⟨nz,mem_univ _⟩)
  have h := (one.trans a).trans
    (mul_le_mul_of_nonneg_right (Few.log_envelope big) (Real.exp_pos _).le)
  rw [moment,Few.envelope,← Real.exp_add,Real.exp_le_exp,drift,eq] at h
  field_simp at h
  rw [threshold,Nat.le_div_iff_mul_le dp]
  have e : (overlap Y z:ℝ)*D ≤ 2*D*(w:ℝ)+8*C*(p:ℝ)^2 := by linarith
  exact_mod_cast e

theorem sample (S : Finset G) (large : 2*p ≤ S.card) (jp : j ≤ p) (sp : 0 < S.card) :
    ∃ Y ⊆ S, Y.card = j ∧ Good Y p S.card 2 := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,card_empty,initial _ _ _ _⟩
  | succ j ih =>
    obtain ⟨Y,sub,sz,good⟩ := ih (by omega)
    have supply : (S \ Y).card + Y.card = S.card := card_sdiff_add_card_eq_card sub
    have cap (v : G) : S.card*freq (S \ Y) id v ≤ 2*(S \ Y).card := by
      have low : freq (S \ Y) id v ≤ 1 := by
        apply card_le_one.mpr
        exact fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      exact (Nat.mul_le_mul_left _ low).trans (by omega)
    obtain ⟨i,hi,next⟩ := good.draw cap (by omega) sp (by omega)
      (fun _ h => (mem_sdiff.mp h).2)
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact ⟨insert i Y,insert_subset a sub,by rw [card_insert_of_notMem b,sz],next⟩

omit [Fintype G] in
theorem subset (sparse : Sparse S D) (sub : Y ⊆ S) : Sparse Y D := by
  intro z nz
  exact (card_le_card (inter_subset_inter sub (image_mono _ sub))).trans (sparse z nz)

theorem fits (wp : 0 < w) (cap : C ≤ 64) (dp : 0 < D) (qd : Q ≤ D) (wide : Q ≤ b^2)
    (le : p ≤ 2*b) : Q*threshold C p D w ≤ budget w*b^2 := by
  have h := Nat.div_mul_le_self (2*D*w+8*C*p^2) D
  have big := Nat.pow_le_pow_left le 2
  have a := Nat.mul_le_mul qd (Nat.mul_le_mul cap big)
  have e := Nat.mul_le_mul_left (D*b^2) wp
  apply Nat.le_of_mul_le_mul_right _ dp
  unfold threshold budget
  linarith only [Nat.mul_le_mul_left Q h,a,e,Nat.mul_le_mul_left (D*w) wide,
    Nat.zero_le (D*b^2*w)]

end ModularGame.Many.Spread
