import ModularGame.Blocking.Push

/-!
# Tight paths preserve the level bound and every gate pays an exit

No path uses a reverse sink arc. When a new gate acquires positive
flow, its former direct exit was unsaturated and on the next layer.
A transition instead would reach a nonsink at the sink layer.
-/
set_option synthInstance.maxSize 512
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f : Arc G → ℕ} {k : ℕ} {P : Finset (Dart G)}
  {l : Vertex G → ℕ} {e : Arc G} {d : Dart G} {q : G}

def flipDir (d : Dart G) : Dart G := (!d.1,d.2)

omit [Fintype G] [AddCommGroup G] in
theorem newly_used (ne : e ≠ back) (old : f e = 0) (pos : 0 < push f P e) :
    fwd e ∈ P := by
  by_contra off
  simp [push,ne,old,off] at pos

omit [AddCommGroup G] in
theorem residual_after (active : N.residual (push f P) d) :
    N.residual f d ∨ flipDir d ∈ P := by
  obtain ⟨e,bit⟩ := d
  obtain ⟨ne,le⟩ := active
  have ne' : bit ≠ back := ne
  cases e
  · change 0 < push f P bit at le
    by_cases zero : f bit = 0
    · exact .inr (newly_used ne' zero le)
    exact .inl ⟨ne',Nat.pos_of_ne_zero zero⟩
  change push f P bit < N.cap bit at le
  by_cases hit : bwd bit ∈ P
  · exact .inr hit
  rw [push,ite_eq_right ne',ite_eq_right hit] at le
  exact .inl ⟨ne',show f bit < N.cap bit by split at le <;> omega⟩

namespace Route
variable (p : Route N f l P)
include p

theorem flipped (inP : flipDir d ∈ P) : l (N.fromV d) = l (N.toV d)+1 := by
  have eq := (p.mem inP).2.1
  rcases d with ⟨_|_,e⟩ <;> exact eq

theorem dual (bound : Dual N (N.residual f) l) : Dual N (N.residual (push f P)) l := by
  refine ⟨bound.1,fun a h => ?_⟩
  rcases residual_after h with old|rev
  · exact bound.2 a old
  rw [p.flipped rev]
  omega

theorem persists (tight : Tight N l d) (now : N.residual (push f P) d) :
    N.residual f d := by
  rcases residual_after now with old|rev
  · exact old
  have := p.flipped rev
  unfold Tight at tight
  omega

theorem old_path {u v : Vertex G} {S : Finset (Dart G)}
    (walk : Trail N (N.residual (push f P)) l u v S) :
    Trail N (N.residual f) l u v S := by
  induction walk with
  | nil => exact .nil _
  | step live tight _ ih => exact .step (p.persists tight live) tight ih

theorem drain_mono (q : G) : f (drain q) ≤ push f P (drain q) := by
  have no : bwd (drain q) ∉ P := fun h =>
    (lt_irrefl (l sink)) (p.lt h)
  rw [push,ite_eq_right (show drain q ≠ back by simp [drain,back]),ite_eq_right no]
  split <;> omega

theorem sound (h : Sound N k f) (bound : Dual N (N.residual f) l) :
    Sound N (k+1) (push f P) := by
  refine ⟨p.valid h,fun q pos => ?_⟩
  rcases Nat.eq_zero_or_pos (f (gate q)) with zero|old
  · have free : N.residual f (fwd (drain q)) := by
      refine ⟨by simp [fwd,drain,back],?_⟩
      change f (drain q) < N.B
      exact (h.drain_le q).trans_lt (by rw [zero]; exact N.bp)
    have level : l sink ≤ l (plus q)+1 := bound.2 _ free
    have clean (g : G) : push f P (link q g) = 0 := by
      have off : f (link q g) = 0 := Nat.eq_zero_of_le_zero ((h.link_le q g).trans zero.le)
      by_contra! onPath
      have mem := newly_used (by simp [link,back]) off (Nat.pos_of_ne_zero onPath)
      have tight : l (minus (N.σ.symm q+g)) = l (plus q)+1 := (p.mem mem).2.1
      have hi : l (minus (N.σ.symm q+g)) ≤ l sink := (p.mem mem).2.2.2.1
      have last : minus (N.σ.symm q+g) = sink := (p.mem mem).2.2.2.2 (by
        change l (minus (N.σ.symm q+g)) = l sink
        omega)
      exact (by simp [minus,sink] at last)
    have leave := (Long.balance (p.valid h)).leave q
    have none : sumAt Prod.fst (fun a : G × G => push f P (link a.1 a.2)) q = 0 := by
      apply sum_eq_zero
      rintro ⟨v,g⟩ _
      change (if v=q then push f P (link v g) else 0) = 0
      split
      · subst v; exact clean g
      rfl
    rw [none,add_zero] at leave
    rwa [leave]
  exact (h.host _ old).trans_le (p.drain_mono q)

end Route
end ModularGame.Blocking
