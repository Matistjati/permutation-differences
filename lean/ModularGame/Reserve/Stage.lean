import ModularGame.Long.Window
import ModularGame.Reserve.Controller

/-!
# Scale comparisons inside the walk phase

These bounds apply at every possible vacancy count, including
the ones reached after adaptive acceptance and rejection decisions.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Long Samples Few

structure Stage (n T w Λ L M F m : ℕ) : Prop extends Size n T w Λ L M F where
  more : 2*L < m
  le : m ≤ startHoles F L

variable {n T w Λ L M F m a z e : ℕ}

namespace Size
variable (h : Size n T w Λ L M F)
include h

theorem wide_seed : L^2 ≤ 256*seed n F := by
  have sq : 8*L^2 ≤ n := by
    have := Nat.pow_le_pow_right h.lp (show 2 ≤ 4 by decide)
    have := h.fourth
    omega
  have cap : M*L^2 ≤ n+L^2 := by rw [h.cut]; exact ceil_upper _ _
  have split := Nat.mod_add_div n (128*F)
  have rem := Nat.mod_lt n (show 0 < 128*F by have := h.fp; omega)
  change n % (128*F) + 128*F*seed n F = n at split
  have big : 4 ≤ seed n F := by
    have := pow_pos h.wp' 10
    have := h.seed_base
    omega
  have small := Nat.mul_le_mul_right (L^2) h.top
  apply Nat.le_of_mul_le_mul_left _ h.fp
  linarith only [sq,cap,split,rem,small,Nat.mul_le_mul_left F big]

theorem start_sq : startHoles F L ≤ L^2 := by
  have low : 2*spread F L ≤ L := by
    have j := h.vs (j:=1) (by decide)
    rw [pow_one] at j
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by have := h.large; omega : 2 ≤ Λ)).trans j
  linarith only [h.height,Nat.mul_le_mul_left L low]

theorem pool_cap : poolSize F L w ≤ n :=
  (Nat.le_mul_of_pos_left _ (h.lp.trans_le (le_trans
    (by omega : L ≤ 2*L) initial_floor))).trans h.pool_room

theorem toll_le : 10*toll w (startHoles F L) m ≤ poolSize F L w := by
  have num : 10*2*(Scale.time w+1) ≤ w^5 := by
    have big := h.wp
    have cmp := Nat.mul_le_mul_right w big
    rw [← sq] at cmp
    have := Nat.pow_le_pow_right h.wp' (show 2 ≤ 5 by decide)
    unfold Scale.time
    omega
  unfold toll poolSize
  exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul
    (Nat.sub_le (startHoles F L) m) num)

theorem slack : 4*startHoles F L ≤ poolSize F L w :=
  (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (le_trans
    (by have := h.wp; omega : 4 ≤ w) (Nat.le_self_pow (by decide : 5 ≠ 0) w)))

end Size

namespace Stage
variable (h : Stage n T w Λ L M F m)
include h

theorem large_m : 2*L ≤ m := h.more.le

theorem mp' : 0 < m := by have := h.more; omega

theorem mL : m*L ≤ 2*F :=
  (Nat.mul_le_mul_right _ h.le).trans h.initial_denom

theorem side : m*L^2 ≤ n :=
  (Nat.mul_le_mul_right _ (h.le.trans h.start_sq)).trans
    (by rw [← pow_add]; exact h.power_le le_rfl)

theorem entry : Scale.quota n m L ≤ M := by
  apply (ceilDiv_le_iff_le_mul (Nat.mul_pos h.mp' h.lp)).mpr
  apply h.cutoff.trans
  rw [sq,mul_comm (m*L)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L (by have := h.more; omega : L ≤ m))

theorem below : Scale.quota n m L ≤ L^3 := by
  have big : 2 ≤ Λ^50 := (by have := h.large; omega : 2 ≤ Λ).trans
    (Nat.le_self_pow (by decide) _)
  have := Nat.mul_le_mul_left M big
  have := h.sparse
  have := h.entry
  omega

theorem above : seed n F ≤ Scale.quota n m L := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos h.mp' h.lp)
  have lower := ceil_lower (Nat.mul_pos h.mp' h.lp) n
  exact (Nat.mul_le_mul_left _ (h.mL.trans (by omega : 2*F ≤ 128*F))).trans
    ((mul_comm _ _).le.trans ((Size.seed_hi n F).trans lower))

theorem length_product : Long.length n m (seed n F) L * (m*L) ≤ 260*F := by
  let d := seed n F
  have one : Scale.quota n m L * (m*L) ≤ n+m*L := ceil_upper _ _
  have two : Long.length n m d L * d ≤ Scale.quota n m L+d := ceil_upper _ _
  have coarse : n ≤ 256*F*d := h.seed_lo
  have over : m*L ≤ m*L*d := Nat.le_mul_of_pos_right _ h.seed_pos
  change Long.length n m d L * (m*L) ≤ _
  apply Nat.le_of_mul_le_mul_right _ h.seed_pos
  change _ * d ≤ _ * d
  linarith only [one,Nat.mul_le_mul_right (m*L) two,coarse,over,Nat.mul_le_mul_right d h.mL]

theorem length_le : Long.length n m (seed n F) L ≤ 260*spread F L := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos h.lp 2)
  have inc : L^2 ≤ m*L := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by have := h.more; omega)
  apply (Nat.mul_le_mul_left _ inc).trans
  linarith only [h.length_product,h.vlo]

theorem visit : 1024*(Scale.time w + Long.length n m (seed n F) L + 2) ≤ L := by
  have inc : 1 ≤ spread F L := h.vp
  have big : 1024 ≤ w := h.wp
  have a : 1024*(16*w+260+2) ≤ w^3 := by
    have := Nat.mul_le_mul_right w (Nat.pow_le_pow_left big 2)
    linarith only [this,big]
  have b : spread F L * w^3 ≤ L := by
    have := h.vs (j:=1) (by decide)
    rw [pow_one] at this
    exact (Nat.mul_le_mul_left _ (h.logs (by decide))).trans this
  unfold Scale.time
  linarith only [h.length_le,Nat.mul_le_mul_left (spread F L) a,
    Nat.mul_le_mul_left w inc,inc,b]

theorem short : Long.length n m (seed n F) L * w^40 ≤ L := by
  have cmp : 260*w^40 ≤ Λ := by
    apply le_trans _ (h.logs (i:=41) (by decide))
    rw [pow_succ' w 40]
    exact Nat.mul_le_mul_right _ (by have := h.wp; omega)
  have := h.vs (j:=1) (by decide)
  rw [pow_one] at this
  linarith only [Nat.mul_le_mul_right (w^40) h.length_le,
    Nat.mul_le_mul_left (spread F L) cmp,this]

theorem copies :
    (m ⌈/⌉ L) * (4*(Long.length n m (seed n F) L * w^10)) ≤ blockSize F L w := by
  let r := Long.length n m (seed n F) L
  have far : (m ⌈/⌉ L)*L ≤ 2*m := (ceil_upper _ _).trans (by have := h.more; omega)
  have short : r*(m*L) ≤ 260*F := h.length_product
  have num : (m ⌈/⌉ L) * r ≤ 520*spread F L := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos h.lp 2)
    linarith only [Nat.mul_le_mul_right (r*L) far,short,h.vlo]
  have low : 2080 ≤ w^40 :=
    (show 2080 ≤ w^2 by have := Nat.pow_le_pow_left h.wp 2; omega).trans
      (Nat.pow_le_pow_right h.wp' (by decide))
  change (m ⌈/⌉ L)*(4*(r*w^10)) ≤ spread F L * w^50
  linarith only [Nat.mul_le_mul_right (w^10) num,
    Nat.mul_le_mul_left (spread F L * w^10) low]

theorem error (small : e ≤ 2*(M*blockSize F L w)) :
    Long.ListRange m n (seed n F) m e w L := by
  have inc : m ≤ M*L :=
    (h.le.trans (h.start_sq.trans h.lower)).trans (Nat.le_mul_of_pos_right _ h.lp)
  have edge : m+e ≤ 3*(M*L) := by
    have := Nat.mul_le_mul_left M h.acap
    omega
  refine ⟨le_rfl,h.le.trans h.start_cap,?_⟩
  linarith only [Nat.mul_le_mul edge h.visit,h.cap,Nat.zero_le n]

theorem window (first : m ≤ a) (total : a ≤ poolSize F L w) (last : m ≤ z)
    (bound : z ≤ poolSize F L w) :
    Long.Window n m a z (seed n F) w L Λ := by
  refine ⟨h.big,h.wp,(h.logs (by decide)).trans h.log_le,h.logs (by decide),
    h.large_m,?_,h.side,first,total.trans h.pool_cap,last,
    (Nat.mul_le_mul h.le bound).trans h.pool_room,h.wide_seed,h.above,h.below,h.short⟩
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le _)).trans h.start_width

theorem short_setting (first : m ≤ a) (total : a ≤ poolSize F L w) :
    Scale.Setting n m a w 1 L :=
  (h.window first total first total).setting

end Stage
end ModularGame.Reserve
