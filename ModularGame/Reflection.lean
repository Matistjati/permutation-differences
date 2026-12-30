module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Reflection insertion

Each occurrence has its own index, even among repeated labels. On the active
indices, a matching records the source. Its destination is determined by the
prescribed difference. Most of the arguments work over any abelian group.
-/

open Finset
noncomputable section
namespace ModularGame

structure Matching (I G : Type*) where
  used : Finset I
  src : I → G

namespace Matching
variable {I G : Type*} [AddCommGroup G]

def dest (M : Matching I G) (x : I → G) (i : I) := M.src i + x i

structure Valid (M : Matching I G) (x : I → G) : Prop where
  left : Set.InjOn M.src ↑M.used
  right : Set.InjOn (M.dest x) ↑M.used

def Free (M : Matching I G) (s : G) := ∀ i ∈ M.used, M.src i ≠ s

def head (M : Matching I G) (x : I → G) (h : G) (i : I) := h - M.dest x i

variable {M : Matching I G} {x : I → G} {h s t u v w : G} {i j : I}

theorem Valid.head_inj (ok : M.Valid x) (h : G) : Set.InjOn (M.head x h) ↑M.used :=
  fun _ hi _ hj e => ok.right hi hj (sub_right_inj.mp e)

/-- An oriented walk from vertex v to the fixed sink s, with an explicit length. -/
inductive Walk (M : Matching I G) (x : I → G) (h s : G) : G → ℕ → Prop
  | stop : Walk M x h s s 0
  | step {i : I} (hi : i ∈ M.used) {n : ℕ} (rest : Walk M x h s (M.head x h i) n) :
      Walk M x h s (M.src i) (n+1)

def Reaches (M : Matching I G) (x : I → G) (h s v : G) := ∃ n, M.Walk x h s v n

theorem reaches_self : M.Reaches x h s s := ⟨0, .stop⟩

theorem Walk.start_free {n : ℕ} (r : M.Walk x h s v n) (hv : M.Free v) :
    v = s ∧ n = 0 := by
  cases r with
  | stop => exact ⟨rfl, rfl⟩
  | @step i hi => exact (hv i hi rfl).elim

theorem Reaches.start_free (r : M.Reaches x h s v) (hv : M.Free v) : v = s := by
  obtain ⟨_, hr⟩ := r
  exact (hr.start_free hv).1

theorem Walk.from_src (ok : M.Valid x) (hs : M.Free s) (hi : i ∈ M.used)
    {n : ℕ} (r : M.Walk x h s (M.src i) n) :
    ∃ k, n = k + 1 ∧ M.Walk x h s (M.head x h i) k := by
  generalize he : M.src i = v at r
  cases r with
  | stop => exact (hs i hi he).elim
  | @step j hj k tail =>
    have : i = j := ok.left hi hj he
    subst j
    exact ⟨k, rfl, tail⟩

/-- Two directed walks starting at the same vertex and ending at holes agree. -/
theorem Walk.unique (ok : M.Valid x) (hs : M.Free s) (ht : M.Free t) {a b : ℕ}
    (r : M.Walk x h s v a) (r' : M.Walk x h t v b) : s = t ∧ a = b := by
  induction r generalizing b with
  | stop =>
    obtain ⟨e, f⟩ := r'.start_free hs
    exact ⟨e, f.symm⟩
  | @step i hi n _ ih =>
    obtain ⟨m, rfl, d⟩ := r'.from_src ok ht hi
    have e := ih d
    exact ⟨e.1, congrArg Nat.succ e.2⟩

theorem Reaches.unique (ok : M.Valid x) (hs : M.Free s) (ht : M.Free t)
    (r : M.Reaches x h s v) (r' : M.Reaches x h t v) : s = t := by
  obtain ⟨_, hr⟩ := r
  obtain ⟨_, hr'⟩ := r'
  exact (hr.unique ok hs ht hr').1

/-- An active arc either lies entirely on the path to the hole or misses it. -/
theorem reaches_iff (ok : M.Valid x) (hs : M.Free s) (hi : i ∈ M.used) :
    M.Reaches x h s (M.src i) ↔ M.Reaches x h s (M.head x h i) := by
  constructor
  · rintro ⟨_, hr⟩
    obtain ⟨n, _, hn⟩ := hr.from_src ok hs hi
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n+1, .step hi hn⟩

open scoped Classical
def path (M : Matching I G) (x : I → G) (h s : G) : Finset I :=
  M.used.filter fun i => M.Reaches x h s (M.src i)

theorem mem_path : i ∈ M.path x h s ↔ i ∈ M.used ∧ M.Reaches x h s (M.src i) :=
  Finset.mem_filter

theorem path_subset : M.path x h s ⊆ M.used := Finset.filter_subset _ _

theorem path_disjoint (ok : M.Valid x) (hs : M.Free s) (ht : M.Free t) (hne : s ≠ t) :
    Disjoint (M.path x h s) (M.path x h t) := by
  rw [disjoint_left]
  intro i hi hj
  exact hne ((mem_path.mp hi).2.unique ok hs ht (mem_path.mp hj).2)

open scoped Classical
/-- The path reversal (prior to adding a new occurrence). -/
def flip (M : Matching I G) (x : I → G) (h s : G) : Matching I G :=
  ⟨M.used, fun i => if M.Reaches x h s (M.src i) then M.head x h i else M.src i⟩

theorem flip_of_hit (hr : M.Reaches x h s (M.src i)) :
    (M.flip x h s).src i = M.head x h i ∧ (M.flip x h s).head x h i = M.src i := by
  simp only [flip, ite_eq_left hr, head, dest]
  exact ⟨trivial, by abel⟩

theorem flip_of_miss (hr : ¬ M.Reaches x h s (M.src i)) :
    (M.flip x h s).src i = M.src i ∧ (M.flip x h s).head x h i = M.head x h i := by
  simp [flip, hr, head, dest]

theorem flip_valid (ok : M.Valid x) (hs : M.Free s) : (M.flip x h s).Valid x := by
  have left : Set.InjOn (M.flip x h s).src ↑M.used := by
    intro i hi j hj he
    by_cases pi : M.Reaches x h s (M.src i) <;> by_cases pj : M.Reaches x h s (M.src j)
    · rw [(flip_of_hit pi).1, (flip_of_hit pj).1] at he
      exact ok.head_inj h hi hj he
    · rw [(flip_of_hit pi).1, (flip_of_miss pj).1] at he
      exact (pj (he ▸ (reaches_iff ok hs hi).mp pi)).elim
    · rw [(flip_of_miss pi).1, (flip_of_hit pj).1] at he
      exact (pi (he.symm ▸ (reaches_iff ok hs hj).mp pj)).elim
    · rw [(flip_of_miss pi).1, (flip_of_miss pj).1] at he
      exact ok.left hi hj he
  have right : Set.InjOn ((M.flip x h s).head x h) ↑M.used := by
    intro i hi j hj he
    by_cases pi : M.Reaches x h s (M.src i) <;> by_cases pj : M.Reaches x h s (M.src j)
    · rw [(flip_of_hit pi).2, (flip_of_hit pj).2] at he
      exact ok.left hi hj he
    · rw [(flip_of_hit pi).2, (flip_of_miss pj).2] at he
      exact (pj ((reaches_iff ok hs hj).mpr (he ▸ pi))).elim
    · rw [(flip_of_miss pi).2, (flip_of_hit pj).2] at he
      exact (pi ((reaches_iff ok hs hi).mpr (he.symm ▸ pj))).elim
    · rw [(flip_of_miss pi).2, (flip_of_miss pj).2] at he
      exact ok.head_inj h hi hj he
  exact ⟨left, fun _ hi _ hj he => right hi hj (congrArg (fun z => h - z) he)⟩

theorem flip_free (ok : M.Valid x) (hs : M.Free s) (ht : M.Free t) (hts : t ≠ s) :
    (M.flip x h s).Free t := by
  intro i hi he
  by_cases pi : M.Reaches x h s (M.src i)
  · rw [(flip_of_hit pi).1] at he
    have r : M.Reaches x h s t := he ▸ (reaches_iff ok hs hi).mp pi
    exact hts (r.start_free ht)
  · rw [(flip_of_miss pi).1] at he
    exact ht i hi he

theorem flip_head_ne (ok : M.Valid x) (hs : M.Free s) (hi : i ∈ M.used) :
    (M.flip x h s).head x h i ≠ s := by
  intro he
  by_cases pi : M.Reaches x h s (M.src i)
  · rw [(flip_of_hit pi).2] at he
    exact hs i hi he
  · rw [(flip_of_miss pi).2] at he
    apply pi
    rw [reaches_iff ok hs hi, he]
    exact reaches_self

variable [DecidableEq I]

/-- Reverse at s, then insert the arc t → s with label x i. -/
def extend (M : Matching I G) (x : I → G) (h s t : G) (i : I) : Matching I G :=
  ⟨insert i M.used, Function.update (M.flip x h s).src i t⟩

@[simp] theorem extend_used : (M.extend x h s t i).used = insert i M.used := rfl
@[simp] theorem extend_src : (M.extend x h s t i).src i = t := by simp [extend]
theorem extend_head (hh : h = x i + s + t) : (M.extend x h s t i).head x h i = s := by
  rw [head, dest, extend_src, hh]
  abel

theorem extend_old (ne : j ≠ i) :
    (M.extend x h s t i).src j = (M.flip x h s).src j ∧
    (M.extend x h s t i).head x h j = (M.flip x h s).head x h j := by
  simp [extend, ne, head, dest]

/-- Correctness for any choice of two distinct free sources. -/
theorem extend_valid (ok : M.Valid x) (hs : M.Free s) (ht : M.Free t)
    (hst : s ≠ t) (hi : i ∉ M.used) (hh : h = x i + s + t) :
    (M.extend x h s t i).Valid x := by
  have old := flip_valid (h := h) ok hs
  have neq : ∀ j ∈ M.used, j ≠ i := fun j hj e => hi (e ▸ hj)
  have ht' := flip_free (h := h) ok hs ht hst.symm
  have left : Set.InjOn (M.extend x h s t i).src ↑(insert i M.used) := by
    intro j ej k ek he
    rcases mem_insert.mp ej with rfl | hj <;> rcases mem_insert.mp ek with rfl | hk
    · rfl
    · rw [extend_src, (extend_old (neq _ hk)).1] at he
      exact (ht' _ hk he.symm).elim
    · rw [extend_src, (extend_old (neq _ hj)).1] at he
      exact (ht' _ hj he).elim
    · rw [(extend_old (neq _ hj)).1, (extend_old (neq _ hk)).1] at he
      exact old.left hj hk he
  have right : Set.InjOn ((M.extend x h s t i).head x h) ↑(insert i M.used) := by
    intro j ej k ek he
    rcases mem_insert.mp ej with rfl | hj <;> rcases mem_insert.mp ek with rfl | hk
    · rfl
    · rw [extend_head hh, (extend_old (neq _ hk)).2] at he
      exact (flip_head_ne ok hs hk he.symm).elim
    · rw [extend_head hh, (extend_old (neq _ hj)).2] at he
      exact (flip_head_ne ok hs hj he).elim
    · rw [(extend_old (neq _ hj)).2, (extend_old (neq _ hk)).2] at he
      exact old.head_inj h hj hk he
  exact ⟨left, fun _ hj _ hk he => right hj hk (congrArg (fun z => h - z) he)⟩

theorem extend_free (ok : M.Valid x) (hs : M.Free s) (hu : M.Free u)
    (hus : u ≠ s) (hut : u ≠ t) : (M.extend x h s t i).Free u := by
  intro j hj he
  by_cases ji : j = i
  · subst j
    exact hut (he.symm.trans extend_src)
  · rw [(extend_old ji).1] at he
    exact flip_free ok hs hu hus j ((mem_insert.mp hj).resolve_left ji) he

/-- For a fixed reflection, paths ending at unselected holes do not change. -/
theorem reaches_extend_iff (ok : M.Valid x) (hs : M.Free s) (hu : M.Free u)
    (hus : u ≠ s) (hi : i ∉ M.used) (hh : h = x i + s + t) :
    (M.extend x h s t i).Reaches x h u v ↔ M.Reaches x h u v := by
  constructor
  · rintro ⟨_, r⟩
    induction r with
    | stop => exact reaches_self
    | @step j hj _ _ ih =>
      by_cases ji : j = i
      · subst j
        rw [extend_head hh] at ih
        exact (hus (ih.start_free hs).symm).elim
      have old : j ∈ M.used := (mem_insert.mp hj).resolve_left ji
      rw [(extend_old ji).1]
      rw [(extend_old ji).2] at ih
      by_cases hj' : M.Reaches x h s (M.src j)
      · rw [(flip_of_hit hj').2] at ih
        exact (hus (ih.unique ok hu hs hj')).elim
      rw [(flip_of_miss hj').1]
      rw [(flip_of_miss hj').2] at ih
      exact (reaches_iff ok hu old).mpr ih
  · rintro ⟨_, r⟩
    induction r with
    | stop => exact reaches_self
    | @step j hj _ tail ih =>
      have ji : j ≠ i := fun e => hi (e ▸ hj)
      have hr : M.Reaches x h u (M.src j) := ⟨_, .step hj tail⟩
      have miss : ¬ M.Reaches x h s (M.src j) := fun r => hus (hr.unique ok hu hs r)
      have hj' : j ∈ (M.extend x h s t i).used := mem_insert_of_mem hj
      rw [← (flip_of_miss miss).1, ← (extend_old ji).1]
      rw [← (flip_of_miss miss).2, ← (extend_old ji).2] at ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .step hj' hn⟩

theorem path_extend_eq (ok : M.Valid x) (hs : M.Free s) (hu : M.Free u)
    (hus : u ≠ s) (hut : u ≠ t) (ht : M.Free t) (hi : i ∉ M.used) (hh : h = x i + s + t) :
    (M.extend x h s t i).path x h u = M.path x h u := by
  ext j
  rw [mem_path, mem_path, reaches_extend_iff ok hs hu hus hi hh]
  by_cases ji : j = i
  · subst j
    rw [extend_src]
    have hn : ¬ M.Reaches x h u t := fun r => hut (r.start_free ht).symm
    simp [hn, hi]
  rw [extend_used, mem_insert, or_iff_right ji, (extend_old ji).1]
  by_cases hj : j ∈ M.used
  · by_cases rh : M.Reaches x h s (M.src j)
    · rw [(flip_of_hit rh).1, reaches_iff ok hu hj]
    · rw [(flip_of_miss rh).1]
  · simp [hj]

end Matching
end ModularGame
