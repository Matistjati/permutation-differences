import ModularGame.Lower.Rays
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Ordered and cheaper insertion with a fixed input order

The recursion averages over the actual ordered hole pairs of each
matching. Both variants admit a logarithmic upper bound on binary input
with at most one exceptional label.
-/
open Finset ModularGame.Matching
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary

variable {I G : Type*} [DecidableEq I] [AddCommGroup G]
    {M : Matching I G} {x : I → G} {p : G × G} {i : I} {S : List I}

def orient (cheap : Bool) (M : Matching I G) (x : I → G) (i : I) (p : G × G) :=
  if cheap then choosePair M x i p else p

def charge (cheap : Bool) (M : Matching I G) (x : I → G) (i : I) (p : G × G) :=
  M.toll x i (orient cheap M x i p)

def after (cheap : Bool) (M : Matching I G) (x : I → G) (i : I) (p : G × G) :=
  M.draw x i (orient cheap M x i p)

variable [Fintype G] [DecidableEq G] {cheap : Bool}

omit [DecidableEq I] in
theorem orient_pair (hp : p ∈ M.holes.offDiag) (x : I → G) (i : I) :
    orient cheap M x i p ∈ M.holes.offDiag := by
  unfold orient
  split
  · exact choosePair_mem hp x i
  · exact hp

omit [DecidableEq I] [DecidableEq G] [Fintype G] in
theorem charge_le (cheap : Bool) (M : Matching I G) (x : I → G) (i : I) (p : G × G) :
    charge cheap M x i p ≤ M.toll x i p := by
  unfold charge orient
  split
  · rw [toll_choosePair]
    exact min_le_left _ _
  · exact le_rfl

/-- Exact expected number of old arcs on the reversed paths. -/
def eval (cheap : Bool) (x : I → G) : List I → Matching I G → ℝ
  | [],_ => 0
  | i::S,M => 𝔼 p ∈ M.holes.offDiag,
      ((charge cheap M x i p : ℝ) + eval cheap x S (after cheap M x i p))

structure Fixed (M : Matching I G) (S : List I) : Prop where
  count : M.holes.card = S.length+1
  nodup : S.Nodup
  fresh : ∀ i ∈ S, i ∉ M.used

omit [DecidableEq I] [AddCommGroup G] in
theorem Fixed.initial (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G]
    (len : S.length + 1 = Fintype.card G) (nodup : S.Nodup) : Fixed (empty I G) S :=
  ⟨by rw [empty_holes,card_univ,len],nodup,by simp [empty]⟩

omit [DecidableEq I] [AddCommGroup G] in
theorem Fixed.two (run : Fixed M (i::S)) : 1 < M.holes.card := by
  rw [run.count,List.length_cons]
  omega

theorem Fixed.step (run : Fixed M (i::S)) (ok : M.Valid x) (hp : p ∈ M.holes.offDiag) :
    (after cheap M x i p).Valid x ∧ Fixed (after cheap M x i p) S := by
  have fresh := run.fresh i (.head _)
  have pair := orient_pair (cheap:=cheap) hp x i
  refine ⟨(draw_exec ok fresh pair).valid ok,?_,(List.nodup_cons.mp run.nodup).2,?_⟩
  · rw [after,draw_holes ok fresh pair,run.count,List.length_cons,Nat.add_sub_cancel]
  · intro j hj
    have ne : j ≠ i := fun e => (List.nodup_cons.mp run.nodup).1 (e ▸ hj)
    exact fun h => (mem_insert.mp h).elim ne (run.fresh j (.tail _ hj))

theorem eval_nonneg (cheap : Bool) (x : I → G) (S : List I) (M : Matching I G) :
    0 ≤ eval cheap x S M := by
  induction S generalizing M with
  | nil => rw [eval]
  | cons i S ih =>
    rw [eval]
    exact expect_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) (ih _)

variable {n : ℕ} [NeZero n]

def bit (n : ℕ) (u : Bool) : ZMod n := if u then 1 else 0
def dir (n : ℕ) (u : Bool) : ZMod n := if u then -1 else 1

omit [NeZero n] in
theorem switch (n : ℕ) (u : Bool) : bit n u + dir n u = bit n (!u) := by
  cases u <;> simp [bit,dir]

omit [NeZero n] in
theorem turn (n : ℕ) (u : Bool) : dir n (!u) = -dir n u := by
  cases u <;> simp [dir]

theorem nonzero (n : ℕ) [NeZero n] (two : 1 < n) (u : Bool) : dir n u ≠ 0 := by
  have h : (1:ZMod n) ≠ 0 := by
    intro g
    have eq := ZMod.val_natCast_of_lt two
    rw [Nat.cast_one,g,ZMod.val_zero] at eq
    omega
  cases u <;> simp [dir,h]

/-- Every occurrence except a distinguished one has its indicated binary value. -/
def Model (x : I → ZMod n) (y : I → Bool) (w : I) : Prop :=
  ∀ i, i ≠ w → x i = bit n (y i)

variable {A : Matching I (ZMod n)} {X : I → ZMod n} {y : I → Bool} {w : I}

theorem binary_step (ok : A.Valid X) (model : Model X y w) (two : 1 < A.holes.card)
    (good : i ≠ w) (cheap : Bool) :
    (𝔼 p ∈ A.holes.offDiag, (charge cheap A X i p : ℝ)) ≤ 4*n/A.holes.card := by
  have size := card_le_univ A.holes
  rw [ZMod.card] at size
  let a := bit n (y i)
  let b := dir n (y i)
  let D := A.dest X w
  have ne := nonzero n (by omega) (y i)
  have bin (j : I) (_ : j ∈ A.used) : X j = a ∨ X j = a+b ∨ A.dest X j = D := by
    by_cases e : j = w
    · exact .inr (.inr (by rw [e]))
    · rw [model j e]
      unfold a b
      rw [switch]
      cases y j <;> cases y i <;> simp
  have sum : ∑ p ∈ A.holes.offDiag, charge cheap A X i p ≤
      (A.holes.card-1) * (4*n) := by
    calc
      _ ≤ ∑ p ∈ A.holes.offDiag, (weight A b (D-(a+b)) p.1 + weight A (-b) (D-a) p.2) := by
        exact sum_le_sum fun p hp => (charge_le _ _ _ _ _).trans
          (toll_weight ok ne hp (model i good) bin)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_first,sum_second,smul_eq_mul,smul_eq_mul,← Nat.mul_add]
        have v := weight_le ok b (D-(a+b))
        have v' := weight_le ok (-b) (D-a)
        rw [ZMod.card] at v v'
        exact Nat.mul_le_mul_left _ (by omega)
  rw [expect_eq_sum_div_card,div_le_div_iff₀ (pair_count_pos two) (by positivity),pair_count]
  exact_mod_cast (show (∑ p ∈ A.holes.offDiag, charge cheap A X i p) * A.holes.card ≤
    4*n*(A.holes.card*(A.holes.card-1)) from
    (Nat.mul_le_mul_right _ sum).trans_eq (by ring))


omit [NeZero n] in
theorem log_step {m : ℝ} (h : 1 < m) : 1/m ≤ Real.log m - Real.log (m-1) := by
  have p : 0 < m := by linarith
  have t : 0 < m-1 := by linarith
  have le := Real.log_le_sub_one_of_pos (div_pos t p)
  rw [Real.log_div t.ne' p.ne',sub_div,div_self p.ne'] at le
  linarith

theorem eval_upper (ok : A.Valid X) (model : Model X y w) (run : Fixed A S) (cheap : Bool) :
    eval cheap X S A ≤ 4*(n:ℝ)*Real.log A.holes.card + if w ∈ S then (n:ℝ) else 0 := by
  induction S generalizing A with
  | nil => simp [eval,run.count]
  | cons i S ih =>
    have two := run.two
    have pm : 1 < (A.holes.card:ℝ) := by exact_mod_cast two
    have pos := card_pos.mp (Nat.cast_pos.mp (pair_count_pos two))
    have cap (p : ZMod n × ZMod n) (hp : p ∈ A.holes.offDiag) :
        eval cheap X S (after cheap A X i p) ≤
          4*(n:ℝ)*Real.log (A.holes.card-1:ℝ) + if w ∈ S then (n:ℝ) else 0 := by
      obtain ⟨ok',run'⟩ := run.step (cheap:=cheap) ok hp
      have bd := ih ok' run'
      rw [run'.count] at bd
      rw [show A.holes.card = S.length+1+1 by rw [run.count,List.length_cons],
        Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact bd
    rw [eval,expect_add_distrib]
    refine (add_le_add_right (expect_le pos cap) _).trans ?_
    have drop := mul_le_mul_of_nonneg_left (log_step pm) (show (0:ℝ) ≤ 4*n by positivity)
    rw [mul_one_div] at drop
    by_cases e : i=w
    · have h : w ∉ S := e ▸ (List.nodup_cons.mp run.nodup).1
      rw [ite_eq_right h,ite_eq_left (List.mem_cons.mpr (.inl e.symm))]
      have le : (𝔼 p ∈ A.holes.offDiag, (charge cheap A X i p:ℝ)) ≤ n := by
        apply expect_le pos
        intro p _
        exact_mod_cast ((charge_le cheap A X i p).trans toll_le).trans
          (ok.card_used_le.trans_eq (ZMod.card n))
      linarith [show (0:ℝ) ≤ 4*n/A.holes.card by positivity]
    · have step := binary_step ok model two e cheap
      simp only [List.mem_cons,Ne.symm e,false_or]
      linarith

/-- At most one arbitrary displacement, inserted at any prescribed time.
The terminal completion does not reverse any old arcs. -/
theorem fixed_upper (model : Model X y w) (len : S.length + 1 = n) (nd : S.Nodup)
    (cheap : Bool) :
    eval cheap X S (empty I (ZMod n)) ≤ 4*(n:ℝ)*Real.log n + n := by
  have b := eval_upper (empty_valid _) model (Fixed.initial _ (by rw [ZMod.card]; exact len) nd) cheap
  rw [empty_holes,card_univ,ZMod.card] at b
  exact b.trans (by split <;> simp)

end ModularGame.Lower.Binary
