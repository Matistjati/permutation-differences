import ModularGame.Change

/-!
# Reflection on the inverse partial permutation

Swapping sources and destinations negates every label. The original
and inverse matchings reverse the same path when the terminal hole s
on the first side is paired to the unused destination h−t determined
by its starting vertex t. Equality is required only on active slots.
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {G I : Type*} [AddCommGroup G]
  {M N : Matching I G} {x : I → G} {h s t v : G} {i : I} {L : List I}

def inverse (M : Matching I G) (x : I → G) : Matching I G := ⟨M.used,M.dest x⟩

structure Dual (M N : Matching I G) (x : I → G) : Prop where
  used : N.used = M.used
  src : ∀ i ∈ M.used, N.src i = M.dest x i

theorem dual_inverse (M : Matching I G) (x : I → G) : M.Dual (M.inverse x) x :=
  ⟨rfl,fun _ _ => rfl⟩

theorem Dual.dest (d : M.Dual N x) (hi : i ∈ M.used) : N.dest (-x) i = M.src i := by
  rw [Matching.dest,d.src i hi,Matching.dest,Pi.neg_apply,add_neg_cancel_right]

theorem Dual.head (d : M.Dual N x) (hi : i ∈ M.used) :
    N.head (-x) h i = h-M.src i := by rw [Matching.head,d.dest hi]

theorem Dual.symm (d : M.Dual N x) : N.Dual M (-x) :=
  ⟨d.used.symm,fun i hi => (d.dest (by rwa [← d.used])).symm⟩

theorem Dual.valid (d : M.Dual N x) (ok : M.Valid x) : N.Valid (-x) := by
  constructor
  · intro i hi j hj eq
    rw [d.used] at hi hj
    rw [d.src i hi,d.src j hj] at eq
    exact ok.right hi hj eq
  · intro i hi j hj eq
    rw [d.used] at hi hj
    rw [d.dest hi,d.dest hj] at eq
    exact ok.left hi hj eq

theorem Dual.hole (d : M.Dual N x) (trace : M.Trace x h s L t) : N.Free (h-t) := by
  intro i hi eq
  rw [d.used] at hi
  rw [d.src _ hi] at eq
  exact trace.stop i hi (by rw [Matching.head,eq,sub_sub_cancel])

theorem Dual.reverse (d : M.Dual N x) (r : M.Reaches x h s t) :
    N.Reaches (-x) h (h-t) (h-s) := by
  obtain ⟨n,walk⟩ := r
  suffices ∀ v, N.Reaches (-x) h v (h-t) → N.Reaches (-x) h v (h-s) from
    this _ reaches_self
  induction walk with
  | stop => exact fun _ a => a
  | @step i hi n _ ih =>
    intro v r
    apply ih
    rw [Matching.head,sub_sub_cancel,← d.src _ hi]
    rw [← d.head hi] at r
    obtain ⟨m,tail⟩ := r
    exact ⟨m+1,.step (by rwa [d.used]) tail⟩

theorem Dual.forward (d : M.Dual N x) (ok : M.Valid x) (hs : M.Free s)
    (endAt : M.Reaches x h s t) (r : N.Reaches (-x) h (h-t) v) :
    M.Reaches x h s (h-v) := by
  obtain ⟨n,walk⟩ := r
  induction walk with
  | stop => rwa [sub_sub_cancel]
  | @step i hi _ _ ih =>
    rw [d.used] at hi
    rw [d.head hi,sub_sub_cancel] at ih
    rw [d.src _ hi]
    exact (reaches_iff ok hs hi).mp ih

theorem Dual.visits (d : M.Dual N x) (ok : M.Valid x) (hs : M.Free s)
    (q : M.Trace x h s L t) :
    N.Reaches (-x) h (h-t) (h-v) ↔ M.Reaches x h s v := by
  have reached : M.Reaches x h s t := ⟨_,q.depth .stop⟩
  constructor
  · intro hit
    simpa only [sub_sub_cancel] using d.forward ok hs reached hit
  intro hit
  have goal := d.symm.forward (v:=v) (d.valid ok) (d.hole q) (d.reverse reached)
  rw [neg_neg,sub_sub_cancel] at goal
  exact goal hit

theorem Dual.flip (d : M.Dual N x) (ok : M.Valid x) (hs : M.Free s)
    (q : M.Trace x h s L t) :
    (M.flip x h s).Dual (N.flip (-x) h (h-t)) x := by
  refine ⟨d.used,?_⟩
  intro i hi
  have iff : N.Reaches (-x) h (h-t) (N.src i) ↔ M.Reaches x h s (M.src i) := by
    rw [d.src i hi,reaches_iff ok hs hi]
    have eq := d.visits (v:=M.head x h i) ok hs q
    rwa [Matching.head,sub_sub_cancel] at eq
  by_cases hit : M.Reaches x h s (M.src i)
  · rw [(flip_of_hit (iff.mpr hit)).1,d.head hi]
    exact (sub_right_inj.mp ((flip_of_hit hit).2.trans (sub_sub_cancel h (M.src i)).symm)).symm
  rw [(flip_of_miss (mt iff.mp hit)).1,d.src _ hi,Matching.dest,Matching.dest,(flip_of_miss hit).1]

variable [Fintype G] [DecidableEq G]

theorem Dual.holes (d : M.Dual N x) : N.holes = M.vacant x := by
  rw [Matching.holes,vacant,d.used,image_congr d.src]

end ModularGame.Matching
