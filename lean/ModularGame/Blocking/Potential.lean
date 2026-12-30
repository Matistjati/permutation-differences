import ModularGame.Blocking.Trail

/-!
# Conservation tested against integer potentials

The same identity proves conservation after augmentation and the
depth estimate comparing two different flow values.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f : Arc G → ℕ} {k : ℕ}

def diff (N : Data G) (z : Vertex G → ℤ) (e : Arc G) :=
  z (head N.σ e) - z (tail e)

def test (N : Data G) (f : Arc G → ℕ) (z : Vertex G → ℤ) :=
  ∑ e, (f e:ℤ)*diff N z e

omit [AddCommGroup G] in
theorem evaluate (p : Arc G → Vertex G) (f : Arc G → ℕ) (z : Vertex G → ℤ) :
    (∑ e, (f e:ℤ)*z (p e)) =
      ∑ v, ((∑ e, if p e=v then f e else 0 : ℕ):ℤ)*z v := by
  simp only [Nat.cast_sum,sum_mul]
  rw [sum_comm (s:=univ) (t:=(univ : Finset (Arc G)))]
  apply sum_congr rfl
  intro e _
  simp [ite_mul]

theorem test_zero (h : N.Valid k f) (z : Vertex G → ℤ) : test N f z = 0 := by
  unfold test diff
  simp only [mul_sub,sum_sub_distrib]
  rw [evaluate,evaluate,sub_eq_zero]
  exact sum_congr rfl fun v _ => by
    have e : (∑ a, if head N.σ a=v then f a else 0) =
      ∑ a, if tail a=v then f a else 0 := h.conserved v
    rw [e]

theorem conserve (h : ∀ z, test N f z = 0) (v : Vertex G) :
    (∑ e, if head N.σ e=v then f e else 0) = ∑ e, if tail e=v then f e else 0 := by
  have eq := h (fun u => if u=v then 1 else 0)
  unfold test diff at eq
  simp only [mul_sub,sum_sub_distrib,sub_eq_zero,mul_ite,mul_one,mul_zero] at eq
  exact_mod_cast eq

theorem ordinary (h : N.Valid k f) (z : Vertex G → ℤ) :
    ∑ e ∈ univ.erase back, (f e:ℤ)*diff N z e = k*(z sink-z source) := by
  have a := test_zero h z
  have eq := add_sum_erase (univ : Finset (Arc G))
    (fun e => (f e:ℤ)*diff N z e) (mem_univ back)
  have size : f back = k := h.forced _ rfl
  rw [show test N f z = _ from rfl] at a
  change _ = test N f z at eq
  rw [a,size,show diff N z back = z source-z sink by rfl] at eq
  linarith

end ModularGame.Blocking
