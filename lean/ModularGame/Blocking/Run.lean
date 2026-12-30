import ModularGame.Blocking.Phase
import ModularGame.Blocking.Depth

/-!
# Dinitz with a depth cutoff

The procedure stops as soon as the requested value is reached.
If the cutoff is reached first, a final truncated search may report
failure. The cost and phase bounds hold in both cases.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f g : Arc G → ℕ} {k j c goal t : ℕ}

inductive Run (N : Data G) (goal : ℕ) :
    ℕ → (Arc G → ℕ) → ℕ → (Arc G → ℕ) → ℕ → ℕ → Prop
  | hit (f : Arc G → ℕ) : Run N goal goal f goal f 0 0
  | fail {k : ℕ} {f : Arc G → ℕ} (short : k < goal) (far : N.horizon < N.distance f) :
      Run N goal k f k f 0 (N.explored f).card
  | more {k j i c b t : ℕ} {f g v : Arc G → ℕ}
      (step : Phase N goal k f j g c) (tail : Run N goal j g i v t b) :
      Run N goal k f i v (t+1) (c+b)

theorem run {k : ℕ} {f : Arc G → ℕ} (ok : Sound N k f) (small : k ≤ goal) :
    ∃ j g t c, Run N goal k f j g t c := by
  rcases small.eq_or_lt with rfl|live
  · exact ⟨_,_,_,_,.hit _⟩
  rcases lt_or_ge N.horizon (N.distance f) with far|short
  · exact ⟨_,_,_,_,.fail live far⟩
  obtain ⟨j,g,c,step⟩ := phase ok live short
  have p := step.bound ok
  rcases p.progress with eq|inc
  · subst j
    exact ⟨_,_,_,_,.more step (.hit _)⟩
  obtain ⟨i,v,t,b,tail⟩ := run p.ok p.hi
  exact ⟨_,_,_,_,.more step tail⟩
termination_by N.horizon+1-N.distance f
decreasing_by omega

structure Result (N : Data G) (goal k : ℕ) (f : Arc G → ℕ)
    (j : ℕ) (g : Arc G → ℕ) (t c : ℕ) : Prop where
  ok : Sound N j g
  lo : k ≤ j
  hi : j ≤ goal
  stop : j=goal ∨ N.horizon < N.distance g
  count : t + N.distance f ≤ N.horizon+1
  price : c ≤ N.phaseCap + t*N.startup + N.unitCost*(j-k)

theorem Run.empty (trace : Run N goal k f j g t c) (same : k=goal) : t=0 := by
  cases trace with
  | hit => rfl
  | fail => rfl
  | more step _ => have := step.live; omega

theorem Run.bound (trace : Run N goal k f j g t c) (ok : Sound N k f) :
    Result N goal k f j g t c := by
  induction trace with
  | hit =>
    exact ⟨ok,le_rfl,le_rfl,.inl rfl,by rw [zero_add]; exact near_le _ _ _,Nat.zero_le _⟩
  | fail short far =>
    exact ⟨ok,le_rfl,short.le,.inr far,by rw [zero_add]; exact near_le _ _ _,
      ok.local_bound.trans (by omega)⟩
  | @more k j i c b t f g v step tail ih =>
    have p := step.bound ok
    have q := ih p.ok
    refine ⟨q.ok,p.lo.trans q.lo,q.hi,q.stop,?_,?_⟩
    · rcases p.progress with eq|inc
      · have := tail.empty eq
        have := step.depth
        omega
      have := q.count
      omega
    have eq : i-k = j-k+(i-j) := by have := q.lo; have := p.lo; omega
    have := q.price
    have := p.price
    rw [eq,mul_add,Nat.succ_mul]
    omega

def Data.work (N : Data G) :=
  N.phaseCap+N.horizon*N.startup+N.unitCost*N.F

theorem Run.count (trace : Run N goal k f j g t c) (ok : Sound N k f) : t ≤ N.horizon := by
  have := (trace.bound ok).count
  have := N.distance_pos f
  omega

theorem Run.work (trace : Run N goal k f j g t c) (ok : Sound N k f) : c ≤ N.work := by
  have h := trace.bound ok
  exact h.price.trans (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right _ (trace.count ok))) (Nat.mul_le_mul_left _
      ((Nat.sub_le _ _).trans h.ok.value)))

theorem Run.succeeds {r : ℕ} {a : Arc G → ℕ} (trace : Run N goal k f j g t c)
    (ok : Sound N k f) (ref : N.Valid r a) (limit : r ≤ N.F) (rp : 0 < r)
    (margin : 3*(goal-1) ≤ 2*r) : j=goal := by
  have h := trace.bound ok
  rcases h.hi.eq_or_lt with same|short
  · exact same
  have far := h.stop.resolve_left short.ne
  exact (not_le.mpr far (depth h.ok (near_dual N _) ref limit rp (by omega))).elim

end ModularGame.Blocking
