import ModularGame.WalkTrial

/-!
# Choosing short-walk trial parameters

A bounds the ratio of holes to available label indices. K bounds
the product of the number of large Fourier coefficients and the
number of walks per start, in units of the group order.
-/
noncomputable section
namespace ModularGame.Samples.Scale

variable {n m a w A K Q e : ℕ}

def time (w : ℕ) := 16*w
def moment (K w : ℕ) := 16384*(K+1)*w
def load (A w Q : ℕ) := (34*A*Q+16)*w
def ratio (A w : ℕ) := 262144*(A+1)*w^2

structure Range (n m a w A Q : ℕ) : Prop where
  big : n < 2^w
  lo : 16 ≤ w
  qp : 0 < Q
  ap : 0 < A
  room : 4*(time w+1) ≤ m
  cap : m*Q ≤ n
  many : m ≤ A*a
  pool : a ≤ n
  distinct : 32*(17*w)^2 ≤ a
  vacancy : 512*w*m ≤ n

theorem Range.wp (c : Range n m a w A Q) : 0 < w := by have := c.lo; omega
theorem Range.mp (c : Range n m a w A Q) : 0 < m := by have := c.room; omega
theorem Range.mn (c : Range n m a w A Q) : m ≤ n :=
  (Nat.le_mul_of_pos_right _ c.qp).trans c.cap
theorem Range.qn (c : Range n m a w A Q) : Q ≤ n :=
  (Nat.le_mul_of_pos_left _ c.mp).trans c.cap
theorem Range.np (c : Range n m a w A Q) : 0 < n := c.mp.trans_le c.mn
theorem Range.nonempty (c : Range n m a w A Q) : 0 < a :=
  Nat.pos_of_mul_pos_left (c.mp.trans_le c.many)

theorem Range.steps (c : Range n m a w A Q) : time w+1 ≤ 17*w := by
  have := c.wp
  unfold time
  omega

theorem Range.mass (c : Range n m a w A Q) :
    load A w Q * m ≤ (34*A+16)*w*n := by
  unfold load
  linarith only [Nat.mul_le_mul_left (34*A*w) c.cap,Nat.mul_le_mul_left (16*w) c.mn]

theorem Range.budget (c : Range n m a w A Q) :
    Virtual.Budget n m (m*Q) (Few.spectral m w) (load A w Q) (time w+1) (ratio A w) := by
  unfold Virtual.Budget
  have line : load A w Q*m^2 + Few.spectral m w*n ≤ (34*A+4112)*w*n*m := by
    unfold Few.spectral
    linarith only [Nat.mul_le_mul_right m c.mass]
  have first := Nat.mul_le_mul line (Nat.mul_le_mul_left 2 c.steps)
  have last := Nat.mul_le_mul (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 4 c.cap)) c.steps
  have sq : w ≤ w^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ c.wp
  unfold ratio Few.spectral at *
  linarith only [first,last,Nat.mul_le_mul_right (n*m) sq,Nat.zero_le (A*n*m*w^2),
    Nat.zero_le (n*m*w^2)]

theorem Range.numerator (c : Range n m a w A Q) (few : Q*e ≤ K*n) :
    Q^2 * (m^2 + Few.spectral m w*(1+2*e)) + m*Q*n ≤ moment K w*(m*Q)*n := by
  have wp := Nat.le_mul_of_pos_right (m*Q*n) c.wp
  unfold Few.spectral moment
  linarith only [Nat.mul_le_mul_right (m*Q) c.cap,
    Nat.mul_le_mul_left (m*Q*w) c.qn, Nat.mul_le_mul_left (m*Q*w) few,
    wp,Nat.zero_le (K*m*Q*n*w),Nat.zero_le (m*Q*n*w)]

theorem Range.energy (c : Range n m a w A Q) (few : Q*e ≤ K*n) :
    (Q:ℝ)^2 * ((m^2 + Few.spectral m w*(1+2*e))/(n:ℝ)) +
        m*Q ≤ moment K w*(m*(Q:ℝ)) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr c.np
  rw [← mul_div_assoc,div_add' _ _ _ np.ne',div_le_iff₀ np]
  have h : (Q:ℝ)^2 * (m^2 + Few.spectral m w*(1+2*e)) + m*Q*n ≤
      moment K w*(m*Q)*(n:ℝ) := by exact_mod_cast c.numerator few
  linarith only [h]

theorem Range.losses (c : Range n m a w A Q) : errorRate (time w) m n a ≤ 1/16 := by
  have left : ((time w:ℝ)+1)^2/a ≤ 1/32 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr c.nonempty)]
    have hi : (32:ℝ)*((time w:ℝ)+1)^2 ≤ a := by
      exact_mod_cast (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left c.steps 2)).trans c.distinct
    linarith only [hi]
  have right : (time w:ℝ)*(m/(n:ℝ)) ≤ 1/32 := by
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr c.np)]
    have hi : (32:ℝ)*time w*m ≤ n := by
      exact_mod_cast (show 32*time w*m ≤ n by unfold time; linarith only [c.vacancy])
    linarith only [hi]
  unfold errorRate
  linarith only [left,right]

theorem Range.loads (c : Range n m a w A Q) :
    (a + (n:ℝ)) * Real.exp (2*intensity m a Q (time w)-load A w Q) ≤ 1/8 := by
  have peak : max (Q:ℝ) (m*Q/(a:ℝ)) ≤ A*Q := by
    apply max_le
    · exact_mod_cast Nat.le_mul_of_pos_left Q c.ap
    rw [div_le_iff₀ (Nat.cast_pos.mpr c.nonempty)]
    exact_mod_cast (show m*Q ≤ A*Q*a by linarith only [Nat.mul_le_mul_right Q c.many])
  have step : (time w:ℝ)+1 ≤ 17*w := by exact_mod_cast c.steps
  have value : Real.exp (2*intensity m a Q (time w)-load A w Q) ≤ Few.decay w := by
    apply Real.exp_le_exp.mpr
    unfold intensity load
    push_cast
    linarith only [mul_le_mul step peak (by positivity) (by positivity)]
  have total : (a:ℝ)+n ≤ 8*n := by exact_mod_cast (show a+n ≤ 8*n by have := c.pool; omega)
  exact (mul_le_mul total value (Real.exp_pos _).le (by positivity)).trans
    (spectral_error c.big c.lo)

end ModularGame.Samples.Scale
