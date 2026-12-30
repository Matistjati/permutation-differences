import ModularGame.Lower.Program
import Mathlib.Data.Int.Interval

/-!
# Disjoint signed intervals for the exact-size construction

Two bounded signed digits record a query and its counter. A third
coefficient separates the two kinds of layer, the stage, the tag and
a type used to balance the sum of omitted differences.
-/
open Function
noncomputable section
namespace ModularGame.Lower.Digits

abbrev Kind := ZMod 5
abbrev Code := St × Tag × Kind

/-- Type 0 occurs once on the selected holes. -/
def offset (r : Kind) : ℤ :=
  if r = 0 then -3 else if r = 1 then -1 else if r = 2 then 1 else if r = 3 then 2 else 3

theorem offset_inj : Injective offset := by
  intro i j
  exact (by decide : ∀ i j, offset i = offset j → i=j) i j

theorem offset_bound : ∀ r, -3 ≤ offset r ∧ offset r ≤ 3 ∧ offset r ≠ 0 := by decide

def idx (c : Code) : ℤ :=
  25 * (c.1.val : ℤ) + 5 * c.2.1.val + c.2.2.val

theorem idx_lt (c : Code) : 0 ≤ idx c ∧ idx c < 350 := by
  have a : c.1.val < 14 := c.1.val_lt
  have b : c.2.1.val < 5 := c.2.1.val_lt
  have d : c.2.2.val < 5 := c.2.2.val_lt
  unfold idx
  omega

theorem idx_inj : Injective idx := by
  rintro ⟨i,j,r⟩ ⟨i',j',r'⟩ e
  have a : j.val < 5 := j.val_lt
  have b : r.val < 5 := r.val_lt
  have a' : j'.val < 5 := j'.val_lt
  have b' : r'.val < 5 := r'.val_lt
  simp only [idx] at e
  exact Prod.ext (ZMod.val_injective 14 (show i.val=i'.val by omega)) (Prod.ext (ZMod.val_injective 5
    (show j.val=j'.val by omega)) (ZMod.val_injective 5 (show r.val=r'.val by omega)))

def even (c : Code) : ℤ := if c = (0,0,1) then 0 else 10 + idx c
def odd (c : Code) : ℤ := if c.1 = 13 ∧ c.2.1 = 0 then -offset c.2.2 else 400 + idx c

theorem even_inj : Injective even := by
  intro c d h
  have a := idx_lt c
  have b := idx_lt d
  unfold even at h
  split at h <;> split at h
  · subst c; subst d; rfl
  · omega
  · omega
  · exact idx_inj (by omega)

theorem odd_inj : Injective odd := by
  intro c d h
  have a := idx_lt c
  have b := idx_lt d
  have u := offset_bound c.2.2
  have v := offset_bound d.2.2
  unfold odd at h
  split at h <;> split at h
  next hc hd =>
    exact Prod.ext (hc.1.trans hd.1.symm)
      (Prod.ext (hc.2.trans hd.2.symm) (offset_inj (neg_inj.mp h)))
  · omega
  · omega
  · exact idx_inj (by omega)

theorem sep (c d : Code) : even c ≠ odd d := by
  have a := idx_lt c
  have b := idx_lt d
  have v := offset_bound d.2.2
  unfold even odd
  split <;> split <;> omega

theorem even_bound (c : Code) : |even c| ≤ 1000 := by
  have a := idx_lt c
  rw [abs_le]
  unfold even
  split <;> omega

theorem odd_bound (c : Code) : |odd c| ≤ 1000 := by
  have a := idx_lt c
  have b := offset_bound c.2.2
  rw [abs_le]
  unfold odd
  split <;> omega

/-- Two balanced digits with strictly separated blocks. -/
theorem peel {r a b c d : ℤ} (h : r*a+b = r*c+d) (h1 : |b| + |d| < r) :
    a = c ∧ b = d := by
  have h2 := abs_le.mp (le_refl |b|)
  have h3 := abs_le.mp (le_refl |d|)
  have hr : 0 < r := lt_of_le_of_lt (by positivity) h1
  rcases lt_trichotomy a c with e|e|e
  · have := mul_le_mul_of_nonneg_left (show a+1 ≤ c by omega) hr.le
    rw [mul_add,mul_one] at this
    omega
  · exact ⟨e,add_left_cancel (by rwa [e] at h : r*c+b=r*c+d)⟩
  · have := mul_le_mul_of_nonneg_left (show c+1 ≤ a by omega) hr.le
    rw [mul_add,mul_one] at this
    omega

variable {n P k : ℕ}

def stride (P k : ℕ) : ℤ := 128*(P:ℤ)*k
def raw (P k : ℕ) (c y z : ℤ) := stride P k*c + (8*(P:ℤ)*z + y)

def addr (n P k : ℕ) (c y z : ℤ) : ZMod n := (raw P k c y z : ℤ)

def Room (n P k : ℕ) : Prop := 524288*P*k ≤ n

structure Bound (P k : ℕ) (c y z : ℤ) : Prop where
  top : |c| ≤ 1000
  low : |y| ≤ 2*(P:ℤ)
  mid : |z| ≤ 5*(k:ℤ)

variable [NeZero P] [NeZero k] {c d y z y' z' : ℤ}

omit [NeZero P] in
theorem Bound.tail (b : Bound P k c y z) :
    |8*(P:ℤ)*z + y| ≤ 42*(P:ℤ)*k := by
  have p : 0 ≤ (P:ℤ) := by positivity
  have t : 1 ≤ (k:ℤ) := by exact_mod_cast NeZero.pos k
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 8*(P:ℤ))]
  nlinarith [b.low,mul_le_mul_of_nonneg_left b.mid p]

omit [NeZero P] in
theorem Bound.whole (b : Bound P k c y z) :
    |raw P k c y z| ≤ 128042*(P:ℤ)*k := by
  unfold raw
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by unfold stride; positivity : 0 ≤ stride P k)]
  calc
    _ ≤ stride P k*1000 + 42*(P:ℤ)*k :=
      add_le_add (mul_le_mul_of_nonneg_left b.top (by unfold stride; positivity)) b.tail
    _ = _ := by unfold stride; ring

theorem digits (size : Room n P k) (b : Bound P k c y z) (b' : Bound P k d y' z')
    (e : addr n P k c y z = addr n P k d y' z') :
    c = d ∧ y = y' ∧ z = z' := by
  have hp := NeZero.pos P
  have hk := NeZero.pos k
  have pos : 0 < (P:ℤ)*k := by positivity
  have r : 524288*(P:ℤ)*k ≤ (n:ℤ) := by exact_mod_cast (show 524288*P*k ≤ n from size)
  have short : |raw P k d y' z' - raw P k c y z| < (n:ℤ) := by
    refine (abs_sub _ _).trans_lt ?_
    linarith [b.whole,b'.whole]
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  have eq := (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd
    (by rw [abs_lt] at short; omega))).symm
  have p := peel (r:=stride P k) eq (by unfold stride; linarith [b.tail,b'.tail])
  have q := peel (r:=8*(P:ℤ)) p.2 (by linarith [b.low,b'.low])
  exact ⟨p.1,q.2,q.1⟩

omit [NeZero P] [NeZero k] in
theorem addr_sub (n P k : ℕ) (c y z d y' z' : ℤ) :
    addr n P k c y z - addr n P k d y' z' = addr n P k (c-d) (y-y') (z-z') := by
  unfold addr
  rw [← Int.cast_sub]
  congr 1
  unfold raw
  ring

omit [NeZero P] [NeZero k] in
theorem addr_add (n P k : ℕ) (c y z d y' z' : ℤ) :
    addr n P k c y z + addr n P k d y' z' = addr n P k (c+d) (y+y') (z+z') := by
  unfold addr
  rw [← Int.cast_add]
  congr 1
  unfold raw
  ring

end ModularGame.Lower.Digits
