import ModularGame.Lower.Exact

/-!
# The sharp single-insertion scale

Integer parameter rounding, the cyclic lower bound for prescribed sizes,
and the matching uniform upper bound for every compatible state.
-/
open Finset Function
noncomputable section
namespace ModularGame.Lower

/-- This is B(n,m,d) in the paper. -/
def scale (n m d : ℝ) := min n (min ((n/m)^2) (n/m * Real.sqrt (n/d)))

theorem scale_one {n m d : ℝ} (hd : 1 ≤ d) (dm : d ≤ m) (mn : m ≤ n) :
    1 ≤ scale n m d := by
  have pm : 0 < m := by linarith
  have pn : 0 < n := by linarith
  have r : 1 ≤ n/m := (one_le_div pm).mpr mn
  have z : 1 ≤ n/d := (one_le_div (by linarith : 0<d)).mpr (dm.trans mn)
  exact le_min (by linarith) (le_min (one_le_pow₀ r)
    (one_le_mul_of_one_le_of_one_le r (by simpa using Real.sqrt_le_sqrt z)))

theorem scale_dilate {n m d c : ℝ} (pn : 0 < n) (pm : 0 < m) (pd : 0 < d)
    (hc : 1 ≤ c) : scale (c*n) m d ≤ c^2 * scale n m d := by
  have pc : 0 < c := by linarith
  have le : c ≤ c^2 := by nlinarith
  unfold scale
  rw [mul_min_of_nonneg _ _ (sq_nonneg c),mul_min_of_nonneg _ _ (sq_nonneg c)]
  apply min_le_min (by gcongr)
  refine min_le_min (by exact le_of_eq (by ring)) ?_
  rw [mul_div_assoc,mul_div_assoc,Real.sqrt_mul pc.le]
  calc
    _ ≤ c * (n/m) * (c * Real.sqrt (n/d)) := by
      have : Real.sqrt c ≤ c := (Real.sqrt_le_left pc.le).mpr le
      gcongr
    _ = _ := by ring

namespace Sizes
variable {N m d : ℝ}

def B (N m d : ℝ) := max 1 (max (m^2/N) (m / Real.sqrt (N/d)))

theorem b_one (N m d : ℝ) : 1 ≤ B N m d := le_max_left _ _

theorem b_le (pd : 0 < d) (d1 : 1 ≤ d) (dm : d ≤ m) (mn : m ≤ N) : B N m d ≤ m := by
  have pn : 0 < N := by linarith
  have pm : 0 < m := by linarith
  have z : 1 ≤ Real.sqrt (N/d) := by
    simpa using Real.sqrt_le_sqrt ((one_le_div pd).mpr (dm.trans mn))
  exact max_le (by linarith) (max_le
    ((div_le_iff₀ pn).mpr (by nlinarith)) (div_le_self pm.le z))

theorem t_one (pn : 0 < N) (pm : 0 < m) (d : ℝ) : 1 ≤ N*B N m d / m^2 := by
  have h : m^2/N ≤ B N m d := le_trans (le_max_left _ _) (le_max_right _ _)
  rw [one_le_div (by positivity),mul_comm]
  exact (div_le_iff₀ pn).mp h

theorem label_room (pn : 0 < N) (pm : 0 < m) (pd : 0 < d) :
    d ≤ B N m d * (N*B N m d / m^2) := by
  have h : m/Real.sqrt (N/d) ≤ B N m d := le_trans (le_max_right _ _) (le_max_right _ _)
  have pb : 0 < B N m d := lt_of_lt_of_le zero_lt_one (b_one _ _ _)
  calc
    _ = (m/Real.sqrt (N/d)) * (N*(m/Real.sqrt (N/d)) / m^2) := by
      have s : 0 < Real.sqrt (N/d) := by positivity
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    _ ≤ _ := by gcongr

theorem long (pn : 0 < N) (pm : 0 < m) (pd : 0 < d) :
    scale N m d ≤ (m / B N m d)^2 * (N*B N m d / m^2) := by
  have pb : 0 < B N m d := lt_of_lt_of_le zero_lt_one (b_one _ _ _)
  suffices scale N m d ≤ N/B N m d by
    exact this.trans_eq (by field_simp)
  have s : 0 < Real.sqrt (N/d) := by positivity
  unfold B
  rw [max_def,max_def]
  split
  · split
    · exact (min_le_of_right_le (min_le_right _ _)).trans_eq (by field_simp)
    · rw [div_one]; exact min_le_left _ _
  · split
    · exact (min_le_of_right_le (min_le_left _ _)).trans_eq (by field_simp)
    · rw [div_one]; exact min_le_left _ _

/-- Choose three positive integers within constant factors of the real targets. -/
theorem round (pd : 1 ≤ d) (dm : d ≤ m) (mn : m ≤ N) :
    ∃ a b t : ℕ, 2 ≤ a ∧ 0 < b ∧ 0 < t ∧ m ≤ (a:ℝ)*b ∧ d ≤ (b:ℝ)*t ∧
       (a:ℝ)^2 * (b*t) ≤ 16*N ∧ scale N m d ≤ (a:ℝ)^2*t := by
  have dp : 0 < d := by linarith
  have pm : 0 < m := by linarith
  have pn : 0 < N := by linarith
  let y := B N m d
  let x := m/y
  let z := N*y/m^2
  have ly : 1 ≤ y := b_one _ _ _
  have py : 0 < y := by linarith
  have lx : 1 ≤ x := (one_le_div py).mpr (b_le dp pd dm mn)
  have px : 0 < x := by linarith
  have lz : 1 ≤ z := t_one pn pm d
  have pz : 0 < z := by linarith
  let a := max 2 ⌈x⌉₊
  let b := ⌈y⌉₊
  let t := ⌈z⌉₊
  have v : y ≤ (b:ℝ) := Nat.le_ceil _
  have w : z ≤ (t:ℝ) := Nat.le_ceil _
  have u' : (a:ℝ) ≤ 2*x := by
    unfold a
    rw [Nat.cast_max]
    apply max_le <;> push_cast <;> linarith [Nat.ceil_lt_add_one px.le]
  have v' : (b:ℝ) ≤ 2*y := by unfold b; linarith [Nat.ceil_lt_add_one py.le]
  have w' : (t:ℝ) ≤ 2*z := by unfold t; linarith [Nat.ceil_lt_add_one pz.le]
  have ua : x ≤ (a:ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨a,b,t,?_,?_,?_,?_,?_,?_,?_⟩
  · exact le_max_left _ _
  · exact_mod_cast (show (0:ℝ) < b by linarith)
  · exact_mod_cast (show (0:ℝ) < t by linarith)
  · calc
      _ = x*y := (div_mul_cancel₀ _ py.ne').symm
      _ ≤ _ := by gcongr
  · exact (show d ≤ y*z from label_room pn pm dp).trans (by gcongr)
  · calc
      _ ≤ (2*x)^2 * ((2*y)*(2*z)) := by gcongr
      _ = _ := by unfold x z; field_simp; ring
  · exact (show scale N m d ≤ x^2*z from long pn pm dp).trans (by gcongr)

end Sizes


namespace Sizes
def rows (a : ℕ) := 420*a^2+1
def run (a : ℕ) := (5*rows a - 3*a)/2
instance rows_nz (a : ℕ) : NeZero (rows a) := ⟨Nat.succ_ne_zero _⟩
theorem run_bounds (a : ℕ) : a ≤ run a ∧ a*3 + 2*run a ≤ rows a*5 ∧ a^2 ≤ run a ∧
    5*rows a ≤ 2*run a + 3*a + 1 := by
  have : a ≤ a^2 := by nlinarith
  unfold run rows
  omega

theorem sidon {a : ℕ} (size : 3 ≤ a) : ∃ U : Finset (ZMod (rows a)), U.card=a ∧ UniqueSums U := by
  obtain ⟨p,hp,ap,lp⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  apply uniqueSums_exists hp (by omega) ap.le
  unfold rows
  nlinarith

/-- Signed digit addresses can double in the integers, so the exact-size
construction need not have an odd row count. -/
theorem integer_bound {a b t N : ℕ} (room : (a:ℝ)^2 * (b*t) ≤ 16 * (N/2^27:ℝ)) :
    Digits.Room N (16*a^2) (b*t) := by
  have z : (524288:ℝ)*(16*(a:ℝ)^2)*(b*t) ≤ (N:ℝ) := by linarith
  unfold Digits.Room
  exact_mod_cast z

end Sizes
open Sizes

/-- All three integer sizes are exact. No divisibility hypotheses are imposed on n. -/
theorem hard_scale {n m d : ℕ} [NeZero n] (two : 2 ≤ m)
    (small : 2^27*m ≤ n) (pd : 1 ≤ d) (dm : d ≤ m) :
    ∃ L, Hard (ZMod n) m d L ∧ scale n m d ≤ (2^27:ℝ)^2 * L := by
  let N := (n:ℝ)/2^27
  have dm' : (d:ℝ) ≤ m := by exact_mod_cast dm
  have pd' : 1 ≤ (d:ℝ) := by exact_mod_cast pd
  have small' : (m:ℝ) ≤ N := by
    unfold N
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast small
  obtain ⟨a,b,t,ha,hb,ht,hm,hd,room,lower⟩ := Sizes.round pd' dm' small'
  let _ : NeZero a := ⟨by omega⟩
  obtain ⟨p,hp,ap,lp⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  obtain ⟨U,hu,s⟩ := uniqueSums_exists (a:=a) (P:=16*a^2) hp (by omega) ap.le (by nlinarith)
  let _ : NeZero b := ⟨hb.ne'⟩
  let _ : NeZero t := ⟨ht.ne'⟩
  have ex := hard_exact (q:=a^2) (m:=m) (d:=d) s (by nlinarith) (by nlinarith)
    (by rw [hu]; exact_mod_cast hm) (integer_bound room) two pd dm (by exact_mod_cast hd)
  refine ⟨a^2*t,ex.weaken ?_,?_⟩
  · rw [Nat.add_mul]
    omega
  · have le := scale_dilate (n:=N) (m:=m) (d:=d) (c:=2^27) (by linarith) (by linarith)
      (by linarith) (by norm_num)
    rw [show (2:ℝ)^27 * N = n by unfold N; ring] at le
    push_cast
    exact le.trans (by gcongr)

/-- Varying the cyclic size by a fixed factor suffices for arbitrary prescribed m and d. -/
theorem hard_scale_family {N M d : ℕ} (two : 2 ≤ M) (MN : M ≤ N) (pd : 1 ≤ d) (dm : d ≤ M) :
    ∃ n : ℕ, n = 2^27*N ∧ ∃ _ : NeZero n, ∃ L, Hard (ZMod n) M d L ∧
      scale n M d ≤ (2^27:ℝ)^2 * L := by
  have : 0 < N := by omega
  let _ : NeZero (2^27*N) := ⟨by positivity⟩
  exact ⟨_,rfl,inferInstance,hard_scale two (Nat.mul_le_mul_left _ MN) pd dm⟩


theorem scale_bound {n m d u : ℝ} (hd : 1 ≤ d) (mn : m ≤ n) (hm : 2 ≤ m)
    (hu : 0 ≤ u) (un : u ≤ n) :
    u * min (1/2) (min (n/(m*(m-1))) (Real.sqrt (n/(d*(m*(m-1))))) ) ≤
    2 * scale n m d := by
  have pm : 0 < m := by linarith
  have pn : 0 < n := by linarith
  have pd : 0 < d := by linarith
  have p : 0 < m - 1 := by linarith
  have e : m ≤ 2*(m-1) := by linarith
  have r : Real.sqrt (n/(d*(m*(m-1)))) ≤ 2*Real.sqrt (n/d)/m := by
    rw [Real.sqrt_le_left (by positivity),div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  rw [scale,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_min_of_nonneg _ _ hu,mul_min_of_nonneg _ _ hu]
  apply min_le_min (by linarith)
  apply min_le_min
  · calc
      _ ≤ n * (n/(m*(m-1))) := by gcongr
      _ ≤ _ := by field_simp; linarith
  · calc
      _ ≤ n * (2*Real.sqrt (n/d)/m) := by gcongr
      _ = _ := by ring

/-- Uniform in the prescribed state, for arbitrary finite abelian groups. -/
theorem best_scale {I G : Type*} [Fintype I] [AddCommGroup G] [Fintype G] [DecidableEq G]
    {M : Matching I G} {x : I → G} (ok : M.Valid x) (two : 1 < M.holes.card)
    {X : Finset G} (nonempty : X.Nonempty) (sm : X.card ≤ M.holes.card) :
    1 + (best M x X : ℝ) ≤ 3 * scale (Fintype.card G) M.holes.card X.card := by
  have a : 1 ≤ (X.card:ℝ) := by exact_mod_cast (show 1 ≤ X.card from card_pos.mpr nonempty)
  have b : (X.card:ℝ) ≤ M.holes.card := by exact_mod_cast sm
  have c : (M.holes.card:ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ _
  have f : (M.used.card:ℝ) ≤ Fintype.card G := by
    exact_mod_cast (le_trans (le_of_eq (card_image_of_injOn ok.1).symm) (card_le_univ _))
  have g : 2 ≤ (M.holes.card:ℝ) := by exact_mod_cast (show 2 ≤ M.holes.card from two)
  have h := (best_mean (x:=x) two nonempty).trans
    ((avgShort_min ok two nonempty).trans (scale_bound a c g (Nat.cast_nonneg _) f))
  linarith [scale_one a b c]

/-- At larger densities the lower bound on 1 + L follows just from the size ratio.
Together with best_scale this applies to every compatible exact triple. -/
theorem worst_exact {n m d : ℕ} [NeZero n] (two : 2 ≤ m) (pd : 1 ≤ d) (dm : d ≤ m)
    (exists_state : Hard (ZMod n) m d 0) :
    ∃ (x : ZMod n → ZMod n) (M : Matching (ZMod n) (ZMod n)),
      (∑ i, x i) = 0 ∧ M.Valid x ∧ M.holes.card = m ∧ (M.pending.image x).card = d ∧
      scale n m d ≤ (2^27:ℝ)^2 * (1 + best M x (M.pending.image x)) ∧
      1 + (best M x (M.pending.image x) : ℝ) ≤ 3 * scale n m d := by
  have get : ∃ L, Hard (ZMod n) m d L ∧ scale n m d ≤ (2^27:ℝ)^2 * (1+L) := by
    by_cases small : 2^27*m ≤ n
    · obtain ⟨L,h,t⟩ := hard_scale two small pd dm
      exact ⟨L,h,t.trans (by gcongr; linarith)⟩
    · have h : (n:ℝ)/m ≤ 2^27 := by
        rw [div_le_iff₀ (by exact_mod_cast (show 0<m by omega) : (0:ℝ)<m)]
        exact_mod_cast le_of_not_ge small
      refine ⟨0,exists_state,?_⟩
      simp only [scale,Nat.cast_zero,add_zero,mul_one]
      exact min_le_of_right_le (min_le_of_left_le (by gcongr))
  obtain ⟨L,⟨x,M,h,ok,hm,hd,z⟩,lo⟩ := get
  refine ⟨x,M,h,ok,hm,hd,lo.trans (by gcongr),?_⟩
  have eq := best_scale (X:=M.pending.image x) ok (by omega)
    (card_pos.mp (by omega)) (by omega)
  rwa [ZMod.card,hm,hd] at eq
end ModularGame.Lower
