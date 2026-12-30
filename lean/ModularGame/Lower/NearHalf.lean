import ModularGame.Lower.Packed
import ModularGame.Lower.Scale

/-!
# Families approaching half the group order

Reverse-paired labels handle every required support size. The packed
embedding gives explicit polynomial inequalities for the two sharp
families, without asymptotic notation.
-/
open Function Finset
noncomputable section
namespace ModularGame.Lower
namespace Packed
variable {d m k : ℕ}

def clip (hd : 0 < d) (i : Fin m) : Fin d := ⟨min i.val (d-1),by omega⟩
def sel (hd : 0 < d) (i : Fin m) : Fin d :=
  if i.val < i.rev.val then clip hd i else (clip hd i.rev).rev

theorem rev_sel (hd : 0 < d) (even : 2 ∣ m) (i : Fin m) :
    sel hd i.rev = (sel hd i).rev := by
  have v := Fin.val_rev i
  have : i.val ≠ i.rev.val := by omega
  simp only [sel,Fin.rev_rev]
  split <;> split <;> first | rfl | omega | rw [Fin.rev_rev]

theorem sel_surj (hd : 0 < d) (even : 2 ∣ m) (dm : d ≤ m) : Surjective (sel (m:=m) hd) := by
  have low (j : Fin d) (h : 2*j.val < m) : ∃ i : Fin m, sel hd i = j := by
    let i : Fin m := ⟨j.val,by omega⟩
    have e : i.val < i.rev.val := by rw [Fin.val_rev]; simp only [i]; omega
    refine ⟨i,?_⟩
    rw [sel,ite_eq_left e]
    apply Fin.ext
    exact min_eq_left (show j.val ≤ d-1 by omega)
  intro j
  by_cases b : 2*j.val < m
  · exact low j b
  · obtain ⟨i,g⟩ := low j.rev (by rw [Fin.val_rev]; omega)
    exact ⟨i.rev,by rw [rev_sel hd even,g,Fin.rev_rev]⟩

theorem label_exists (hd : 0 < d) (even : 2 ∣ m) (dm : d ≤ m) (dk : d ≤ k)
    (odd : Nat.Coprime 2 k) :
    ∃ r : Fin m → ZMod k, (univ.image r).card = d ∧ ∑ i, r i = 0 := by
  have two : IsUnit (2 : ZMod k) := by simpa using (ZMod.isUnit_iff_coprime 2 k).mpr odd
  let val (j : Fin d) := (j.val : ZMod k)
  let a (j : Fin d) := val j - val j.rev
  have eq (j : Fin d) : a j + ((d-1:ℕ):ZMod k) = 2*val j := by
    have s : j.val + j.rev.val = d-1 := by rw [Fin.val_rev]; omega
    unfold a val
    rw [← s,Nat.cast_add]
    ring
  have inj : Injective a := by
    intro i j e
    have h : val i = val j := two.mul_right_inj.mp (by rw [← eq,← eq,e])
    have u (i : Fin d) : (val i).val = i.val := ZMod.val_natCast_of_lt (i.isLt.trans_le dk)
    exact Fin.ext ((u i).symm.trans ((congrArg ZMod.val h).trans (u j)))
  let r := a ∘ (sel (m:=m) hd)
  refine ⟨r,?_,?_⟩
  · have e : univ.image (sel (m:=m) hd) = univ := by
      ext j
      obtain ⟨i,g⟩ := sel_surj hd even dm j
      exact iff_of_true (mem_image.mpr ⟨i,mem_univ _,g⟩) (mem_univ _)
    unfold r
    rw [← image_image,e,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · have z (i : Fin m) : r (Fin.revPerm i) = - r i := by
      simp only [r,comp_apply,a,Fin.revPerm_apply,rev_sel hd even,Fin.rev_rev,neg_sub]
    have w := Equiv.sum_comp Fin.revPerm r
    simp only [z,sum_neg_distrib] at w
    exact two.mul_right_inj.mp (by rw [mul_zero,two_mul]; exact eq_neg_iff_add_eq_zero.mp w.symm)


open Sizes
variable {a b t : ℕ}

theorem rows_coprime (a : ℕ) : Nat.Coprime (rows a) 420 := by
  rw [rows,Nat.add_comm,Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem hard_packed [NeZero b] [NeZero t] (big : 3 ≤ a) (div : 28 ∣ a*b)
    (pd : 1 ≤ d) (dm : d ≤ a*b) (dk : d ≤ b*t)
    (cop : Nat.Coprime (140*rows a) (b*t)) :
    Hard (ZMod (size (rows a) (b*t))) (a*b) d (28*((run a+2)*t) - 1) := by
  obtain ⟨U,hu,s⟩ := sidon big
  have rb := run_bounds a
  let _ : NeZero (run a) := ⟨by omega⟩
  obtain ⟨D⟩ := board_exists (U:=U) (q:=run a) (by omega) (by omega)
  obtain ⟨C⟩ := clock_exists (k:=b*t) D
  obtain ⟨A⟩ := marks_exists (t:=t) (b:=b) (U:=U) (m:=a*b) (by rw [hu])
  have x := (rows_coprime a).of_dvd_right (show 5 ∣ 420 by decide)
  have g : Nat.Coprime 28 (rows a) := ((rows_coprime a).of_dvd_right (by decide : 28 ∣ 420)).symm
  have y : Nat.Coprime (rows a*5) (b*t) :=
    cop.of_dvd_left (by exact ⟨28,by ring⟩)
  have z : Nat.Coprime 28 (rows a*5*(b*t)) := (g.mul_right (by decide : Nat.Coprime 28 5)).mul_right
    (cop.of_dvd_left (dvd_mul_of_dvd_left (by decide : 28 ∣ 140) _))
  have even := dvd_trans (show 2 ∣ 28 by decide) div
  have odd := cop.of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 140) _)
  obtain ⟨r,supp,sum⟩ := label_exists pd even dm dk odd
  have hm : 1 < a*b := (show 1 < a by omega).trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos _))
  exact hard_marks C s A x y z hm div r supp sum

theorem three (a t : ℕ) : Nat.Coprime (140*rows a) (3^t) :=
  ((by decide : Nat.Coprime 140 3).mul_left ((rows_coprime a).of_dvd_right
    (by decide : 3 ∣ 420))).pow_right t

/-- Error relative to n/(2b), with all quantities integral. -/
theorem error (a b t : ℕ) (pt : 1 ≤ t) :
    size (rows a) (b*t) ≤ b * (2*(28*((run a+2)*t)-1) + 84*a*t) := by
  have rb := (run_bounds a).2.2.2
  have t1 := Nat.mul_le_mul_right t rb
  calc
    _ = b * (28 * ((5*rows a)*t)) := by unfold size; ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      simp only [Nat.add_mul,Nat.mul_assoc] at t1 ⊢
      omega

end Packed


open Sizes Packed

/-- The order grows quadratically with the number of holes. All remaining
values agree, and the loss from n/2 is at most 42m. -/
theorem near_half_one {m : ℕ} (hm : 3 ≤ m) (div : 28 ∣ m) :
    ∃ n : ℕ, ∃ _ : NeZero n, m^2 ≤ n ∧ n ≤ 58940*m^2 ∧
      ∃ L, Hard (ZMod n) m 1 L ∧ n ≤ 2*L + 84*m := by
  refine ⟨size (rows m) (1*1),inferInstance,?_,?_,28*((run m+2)*1)-1,?_,?_⟩
  · unfold size rows
    nlinarith
  · unfold size rows
    nlinarith
  · simpa only [Nat.mul_one] using hard_packed (b:=1) (t:=1) hm (by simpa)
      (by decide : 1 ≤ 1) (by omega) (by decide) (by simp)
  · simpa only [one_mul,mul_one] using Packed.error m 1 1 (by decide)

/-- The order grows cubically with the number of holes. All remaining
values are distinct, and the loss from n/2 is at most 126m². -/
theorem near_half_distinct {m : ℕ} (hm : 3 ≤ m) (div : 28 ∣ m) :
    ∃ n : ℕ, ∃ _ : NeZero n, m^3 ≤ n ∧ n ≤ 176820*m^3 ∧
      ∃ L, Hard (ZMod n) m m L ∧ n ≤ 2*L + 252*m^2 := by
  let t := 3^(Nat.log 3 m).succ
  have mt : m ≤ t := (Nat.lt_pow_succ_log_self (by decide : 1 < 3) m).le
  have tm : t ≤ 3*m := by
    unfold t
    rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 3)]
    exact Nat.pow_log_le_self _ (by omega)
  let _ : NeZero t := ⟨by omega⟩
  refine ⟨size (rows m) (1*t),inferInstance,?_,?_,28*((run m+2)*t)-1,?_,?_⟩
  · calc
      _ = m^2*m := by ring
      _ ≤ size (rows m) (1*t) := by
        unfold size rows
        rw [one_mul,← mul_assoc]
        exact Nat.mul_le_mul (by nlinarith) mt
  · calc
      _ ≤ (58940*m^2)*(3*m) := by
        unfold size rows
        rw [one_mul,← mul_assoc]
        exact Nat.mul_le_mul (by nlinarith) tm
      _ = _ := by ring
  · simpa only [Nat.mul_one] using hard_packed (b:=1) (t:=t) hm (by simpa)
      (by omega : 1 ≤ m) (by omega) (by omega) (by rw [one_mul]; exact three m _)
  · have h := Packed.error m 1 t (by omega)
    rw [one_mul] at h
    rw [one_mul]
    exact h.trans (by nlinarith)

end ModularGame.Lower
