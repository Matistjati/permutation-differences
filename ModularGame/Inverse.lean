module

public import ModularGame.Completion

@[expose] public section

/-!
# Recovering a predecessor of a reflection insertion

Fix the output, the last index and the other original hole. After
deleting the last arc, start at that hole and follow the flipped arcs
forwards. The vertices reached are exactly those on the original
backward search. The reconstruction needs no record of the path.
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {I G : Type*} [AddCommGroup G]
  {M : Matching I G} {x f : I → G} {h s t v : G} {i : I} {A : Finset I}

/-- Sources on active indices. No constraint is imposed elsewhere. -/
def Agrees (M : Matching I G) (f : I → G) := ∀ i ∈ M.used, M.src i = f i

/-- Traversal in the forward direction after deleting the new arc. -/
inductive Forward (A : Finset I) (x f : I → G) (h s : G) : G → Prop
  | start : Forward A x f h s s
  | next {i : I} (hi : i ∈ A) (prev : Forward A x f h s (f i)) :
      Forward A x f h s (h - (f i + x i))

theorem reaches_forward
    (out : (M.flip x h s).Agrees f) (r : M.Reaches x h s v) :
    Forward M.used x f h s v := by
  obtain ⟨n,d⟩ := r
  induction d with
  | stop => exact .start
  | @step i hi n rest ih =>
    have hit := flip_of_hit (show M.Reaches x h s (M.src i) from ⟨n+1,.step hi rest⟩)
    have e : f i = M.head x h i := (out i hi).symm.trans hit.1
    have old : h - (f i + x i) = M.src i := by
      rw [← out i hi]
      exact hit.2
    rw [← old]
    exact .next hi (by rwa [e])

theorem forward_reaches (out : (M.flip x h s).Agrees f)
    (r : Forward M.used x f h s v) : M.Reaches x h s v := by
  induction r with
  | start => exact reaches_self
  | @next i hi _ ih =>
    by_cases hit : M.Reaches x h s (M.src i)
    · rw [← out i hi]
      change M.Reaches x h s ((M.flip x h s).head x h i)
      rwa [(flip_of_hit hit).2]
    · have e := (out i hi).symm.trans (flip_of_miss hit).1
      exact (hit (e ▸ ih)).elim

open scoped Classical in
def reconstruct (A : Finset I) (x f : I → G) (h s : G) (i : I) :=
  if Forward A x f h s (f i) then h - (f i + x i) else f i

theorem flip_inverse (ok : M.Valid x) (hs : M.Free s) (out : (M.flip x h s).Agrees f) :
    M.Agrees (reconstruct M.used x f h s) := by
  intro i hi
  unfold reconstruct
  by_cases hit : M.Reaches x h s (M.src i)
  · have eq := flip_of_hit hit
    have e := (out i hi).symm.trans eq.1
    have reach : M.Reaches x h s (f i) := e.symm ▸ (reaches_iff ok hs hi).mp hit
    rw [ite_eq_left (reaches_forward out reach),← out i hi]
    exact eq.2.symm
  · have e := (out i hi).symm.trans (flip_of_miss hit).1
    have miss : ¬ Forward M.used x f h s (f i) :=
      fun r => hit (e ▸ forward_reaches out r)
    rw [ite_eq_right miss]
    exact e.symm

variable [DecidableEq I]

/-- With the inserted source t fixed by the output, s is the only
remaining choice in the inverse, and it must differ from t. -/
theorem insertion_inverse (ok : M.Valid x) (hs : M.Free s) (hi : i ∉ M.used)
    (out : (M.extend x h s t i).Agrees f) :
    t = f i ∧ M.Agrees (reconstruct M.used x f h s) := by
  have ht := out i (mem_insert_self _ _)
  rw [extend_src] at ht
  refine ⟨ht,flip_inverse ok hs ?_⟩
  intro j hj
  have ne : j ≠ i := fun e => hi (e ▸ hj)
  exact (extend_old ne).1.symm.trans (out j (mem_insert_of_mem hj))

end ModularGame.Matching
