import ModularGame.Blocking.Potential

/-!
# Sending one unit along a tight residual path
-/
set_option synthInstance.maxSize 512
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f : Arc G → ℕ} {k : ℕ} {P : Finset (Dart G)}
  {l : Vertex G → ℕ} {e : Arc G}

abbrev Route (N : Data G) (f : Arc G → ℕ) (l : Vertex G → ℕ) :=
  Trail N (N.residual f) l source sink

def push (f : Arc G → ℕ) (P : Finset (Dart G)) (e : Arc G) :=
  if e=back then f e + 1 else if fwd e ∈ P then f e+1 else if bwd e ∈ P then f e-1 else f e

def delta (P : Finset (Dart G)) (e : Arc G) : ℤ :=
  (if fwd e ∈ P then 1 else 0) - (if bwd e ∈ P then 1 else 0)

namespace Route
variable (p : Route N f l P)
include p

theorem fwd_free (a : fwd e ∈ P) : e ≠ back ∧ f e < N.cap e :=
  (Trail.mem p a).1

theorem bwd_free (a : bwd e ∈ P) : e ≠ back ∧ 0 < f e :=
  (Trail.mem p a).1

theorem disjoint (a : fwd e ∈ P) : bwd e ∉ P := by
  intro b
  have one : l (head N.σ e) = l (tail e)+1 := (Trail.mem p a).2.1
  have two : l (tail e) = l (head N.σ e)+1 := (Trail.mem p b).2.1
  omega

theorem increment (e : Arc G) :
    (push f P e:ℤ) = f e + (if e = back then 1 else 0) + delta P e := by
  unfold push delta
  by_cases a : fwd e ∈ P
  · have ne := (p.fwd_free a).1
    simp [a,ne,p.disjoint a]
  by_cases b : bwd e ∈ P
  · obtain ⟨ne,h⟩ := p.bwd_free b
    simp [a,b,ne]
    omega
  simp only [a,b,ite_false]
  split <;> simp

theorem signed (z : Vertex G → ℤ) :
    (∑ e, delta P e * diff N z e) = z sink-z source := by
  have eq := p.telescope z
  have all : (univ.filter (fun d => d ∈ P)) = P := by simp
  rw [← all,sum_filter,Fintype.sum_prod_type] at eq
  rw [← eq,Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  change _ = (if fwd e ∈ P then diff N z e else 0) +
    (if bwd e ∈ P then z (tail e)-z (head N.σ e) else 0)
  unfold delta diff
  split_ifs <;> ring

theorem balanced (h : N.Valid k f) (z : Vertex G → ℤ) : test N (push f P) z = 0 := by
  have reserve : (∑ e, (if e=back then (1:ℤ) else 0)*diff N z e) =
      z source - z sink := by
    simp only [ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true]
    rfl
  unfold test
  simp only [p.increment,add_mul,sum_add_distrib,reserve,p.signed]
  change test N f z + _ + _ = 0
  rw [test_zero h]
  ring

theorem live_le (e : Arc G) (ne : e ≠ back) (old : f e ≤ N.cap e) :
    push f P e ≤ N.cap e := by
  rw [push,ite_eq_right ne]
  split
  next a => exact (p.fwd_free a).2
  split <;> omega

theorem bound (h : Sound N k f) (e : Arc G) :
    push f P e ≤ (N.net (k+1)).cap e := by
  rcases e with a|q|q|q|⟨q,g⟩
  · cases a
    change push f P back ≤ k+1
    have old : f back = k := h.valid.forced _ rfl
    simp [push,old]
  · exact p.live_le (feed q) (by simp [feed,back]) (h.covered _)
  · exact p.live_le (gate q) (by simp [gate,back]) (h.covered _)
  · exact p.live_le (drain q) (by simp [drain,back]) (h.covered _)
  by_cases hg : g ∈ N.D
  · have old := h.valid.bounded (link q g)
    change push f P (link q g) ≤ _
    simp only [Data.net,Long.graph,Long.caps,link,hg,ite_true] at old ⊢
    unfold push
    split_ifs <;> omega
  · have le := p.live_le (link q g) (by simp [link,back]) (h.covered _)
    simpa [Data.net,Data.cap,Long.graph,Long.caps,link,hg] using le

theorem valid (h : Sound N k f) : N.Valid (k+1) (push f P) := by
  refine ⟨p.bound h,?_,conserve (p.balanced h.valid)⟩
  rintro (a|a) req
  · cases a
    change push f P back = k+1
    have old : f back = k := h.valid.forced _ rfl
    simp [push,old]
  cases req

end Route
end ModularGame.Blocking
