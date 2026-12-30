import ModularGame.Blocking.Totals
import ModularGame.Blocking.Levels

/-!
# A short residual path while the flow value is small

Truncate the distance potential two layers before the sink. It is
constant on every unused destination since there are residual arcs
through its gate and on to the sink. The comparison can therefore
use an arbitrary reference flow, even one containing cycles.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f g : Arc G → ℕ} {k r : ℕ} {l : Vertex G → ℕ}

def clip (l : Vertex G → ℕ) (u : Vertex G) : ℤ := ((min (l u) (l sink-2) : ℕ):ℤ)

theorem clip_le (h : Sound N k f) (dual : Dual N (N.residual f) l)
    (u v : Vertex G) (step : l v ≤ l u+1) :
    clip l v - clip l u ≤ toll f u := by
  unfold clip
  rcases u with ⟨_|_⟩|⟨b,q⟩
  · change _ ≤ (1:ℤ)
    omega
  · change _ ≤ (0:ℤ)
    change l v ≤ l sink+1 at step
    change _ - ((min (l sink) (l sink - 2):ℕ):ℤ) ≤ _
    omega
  by_cases used : 0 < f (gate q)
  · rw [toll,ite_eq_left used]; omega
  rw [toll,ite_eq_right used]
  have free : N.residual f (fwd (drain q)) :=
    ⟨by simp [fwd,drain,back],show f (drain q)<N.B by have := h.drain_le q; have := N.bp; omega⟩
  have gateFree : N.residual f (fwd (gate q)) :=
    ⟨by simp [fwd,gate,back],show f (gate q)<N.C by have := N.cp; omega⟩
  have out : l sink ≤ l (plus q)+1 := dual.2 _ free
  have go : l (plus q) ≤ l (minus q)+1 := dual.2 _ gateFree
  cases b
  · change _ - ((min (l (minus q)) (l sink - 2):ℕ):ℤ) ≤ _
    omega
  change _ - ((min (l (plus q)) (l sink - 2):ℕ):ℤ) ≤ _
  omega

theorem clip_edge (h : Sound N k f) (dual : Dual N (N.residual f) l)
    (ref : N.Valid r g) (limit : r ≤ N.F) (e : Arc G) (ne : e ≠ back) :
    (g e:ℤ)*diff N (clip l) e - f e*diff N (clip l) e ≤ g e*toll f (tail e) + f e := by
  have tn := toll_nonneg f (tail e)
  rcases le_or_gt (g e) (f e) with le|gt
  · by_cases used : 0 < f e
    · have walk : N.residual f (bwd e) := ⟨ne,used⟩
      have step : l (tail e) ≤ l (head N.σ e)+1 := dual.2 _ walk
      have low : -1 ≤ diff N (clip l) e := by unfold diff clip; omega
      have bound := mul_le_mul_of_nonneg_right low
        (show (0:ℤ) ≤ f e-(g e:ℤ) by omega)
      linarith only [bound,mul_nonneg (Int.natCast_nonneg (g e)) tn,Int.natCast_nonneg (g e)]
    have a : f e=0 := by omega
    have b : g e=0 := by omega
    simp [a,b]
  have walk : N.residual f (fwd e) :=
    ⟨ne,gt.trans_le ((ref.bounded e).trans (N.cap_mono limit e))⟩
  have step : l (head N.σ e) ≤ l (tail e)+1 := dual.2 _ walk
  have high : diff N (clip l) e ≤ toll f (tail e) := clip_le h dual _ _ step
  have bound := mul_le_mul_of_nonneg_left high (show (0:ℤ) ≤ g e-(f e:ℤ) by omega)
  linarith only [bound,mul_nonneg (Int.natCast_nonneg (f e)) tn,Int.natCast_nonneg (f e)]

theorem compare (h : Sound N k f) (dual : Dual N (N.residual f) l)
    (ref : N.Valid r g) (limit : r ≤ N.F) :
    r*(l sink-2) ≤ k*(l sink-2) + r+2*k+4*k*N.C := by
  let A := (univ : Finset (Arc G)).erase back
  have cmp := sum_le_sum (s:=A) fun e he =>
    clip_edge h dual ref limit e (mem_erase.mp he).1
  have up : ∑ e ∈ A, ((g e:ℤ)*toll f (tail e) + f e) ≤
      ∑ e, ((g e:ℤ)*toll f (tail e) + f e) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun e _ _ => add_nonneg (mul_nonneg (Int.natCast_nonneg _) (toll_nonneg _ _))
        (Int.natCast_nonneg _))
  have a := cmp.trans up
  unfold A at a
  rw [sum_sub_distrib,ordinary ref,ordinary h.valid,sum_add_distrib,← Nat.cast_sum] at a
  have mu : clip l sink = ((l sink-2:ℕ):ℤ) := by unfold clip; rw [min_eq_right (by omega)]
  have src : clip l source = 0 := by simp [clip,dual.1]
  rw [mu,src,sub_zero] at a
  have low := Nat.cast_le (α:=ℤ) |>.mpr (total_mass h)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at low
  have bound : (r:ℤ)*((l sink-2:ℕ):ℤ) ≤ k*((l sink-2:ℕ):ℤ)+r+2*k+4*k*N.C := by
    linarith only [a,low,local_mass h ref]
  exact_mod_cast bound

theorem depth (h : Sound N k f) (dual : Dual N (N.residual f) l)
    (ref : N.Valid r g) (limit : r ≤ N.F) (rp : 0 < r) (gap : 3*k ≤ 2*r) :
    l sink ≤ N.horizon := by
  have le := compare h dual ref limit
  have kx := Nat.mul_le_mul_right (l sink-2) gap
  have kc := Nat.mul_le_mul_right N.C gap
  have bound : r*(l sink-2) ≤ r*(7+8*N.C) := by linarith only [le,kx,kc,gap]
  have small := Nat.le_of_mul_le_mul_left bound rp
  have := N.cp
  unfold Data.horizon
  omega

end ModularGame.Blocking
