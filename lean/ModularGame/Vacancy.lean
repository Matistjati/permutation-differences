import ModularGame.Change

/-!
# Vacancies and protected components of a reflection

A vertex has a vacancy when it has no incoming arc or no outgoing
arc. Reversals preserve this predicate and the stronger property
of being isolated. A closed set is a union of components of the
underlying undirected graph.
-/
open Finset
noncomputable section
namespace ModularGame.Matching

variable {G I : Type*} [AddCommGroup G] {M N : Matching I G}
  {x : I → G} {h s t v : G} {C : G → Prop} {c : ℕ}

def Closed (M : Matching I G) (x : I → G) (h : G) (C : G → Prop) :=
  ∀ i ∈ M.used, C (M.src i) ↔ C (M.head x h i)

theorem Closed.along (closed : M.Closed x h C) (r : M.Reaches x h s v) :
    C v ↔ C s := by
  obtain ⟨_,r⟩ := r
  induction r with
  | stop => rfl
  | step used _ ih => exact (closed _ used).trans ih

theorem Closed.flip (closed : M.Closed x h C) (s : G) : (M.flip x h s).Closed x h C := by
  intro i hi
  by_cases hit : M.Reaches x h s (M.src i)
  · rw [(flip_of_hit hit).1,(flip_of_hit hit).2]
    exact (closed i hi).symm
  · rw [(flip_of_miss hit).1,(flip_of_miss hit).2]
    exact closed i hi

theorem Changes.closed (run : Changes x h M N c) (a : M.Closed x h C) : N.Closed x h C := by
  induction run with
  | nil => exact a
  | step _ _ _ ih => exact ih (a.flip _)

variable [Fintype G] [DecidableEq G]

def Vacancy (M : Matching I G) (x : I → G) (h v : G) :=
  M.Free v ∨ v ∈ M.starts x h

theorem Vacancy.flip (a : M.Vacancy x h v) (ok : M.Valid x) (hs : M.Free s) :
    (M.flip x h s).Vacancy x h v := by
  rcases a with free | start
  · by_cases eq : v = s
    · subst v
      exact Or.inr (mem_starts.mpr fun _ hi => flip_head_ne ok hs hi)
    exact Or.inl (flip_free ok hs free eq)
  by_cases reach : M.Reaches x h s v
  · left
    intro i hi eq
    by_cases hit : M.Reaches x h s (M.src i)
    · rw [(flip_of_hit hit).1] at eq
      exact mem_starts.mp start _ hi eq
    · rw [(flip_of_miss hit).1] at eq
      exact hit (eq.symm ▸ reach)
  right
  apply mem_starts.mpr
  intro i hi eq
  by_cases hit : M.Reaches x h s (M.src i)
  · rw [(flip_of_hit hit).2] at eq
    exact reach (eq ▸ hit)
  · rw [(flip_of_miss hit).2] at eq
    exact mem_starts.mp start _ hi eq

theorem Changes.vacancy (run : Changes x h M N c) (ok : M.Valid x) (a : M.Vacancy x h v) :
    N.Vacancy x h v := by
  induction run with
  | nil => exact a
  | step free _ _ ih => exact ih (flip_valid ok free) (a.flip ok free)

theorem Changes.isolated (run : Changes x h M N c) (free : M.Free v) (start : v ∈ M.starts x h) :
    N.Free v ∧ v ∈ N.starts x h := by
  induction run with
  | nil => exact ⟨free,start⟩
  | @step M N s t L c hs trace _ ih =>
    apply ih
    · intro i hi eq
      by_cases hit : M.Reaches x h s (M.src i)
      · rw [(flip_of_hit hit).1] at eq
        exact mem_starts.mp start _ hi eq
      · rw [(flip_of_miss hit).1] at eq
        exact free _ hi eq
    · apply mem_starts.mpr
      intro i hi eq
      by_cases hit : M.Reaches x h s (M.src i)
      · rw [(flip_of_hit hit).2] at eq
        exact free _ hi eq
      · rw [(flip_of_miss hit).2] at eq
        exact mem_starts.mp start _ hi eq

structure Opened (M N : Matching I G) (x : I → G) (h : G) (T : Finset G)
    (C : G → Prop) (c : ℕ) : Prop where
  run : Changes x h M N c
  work : c ≤ M.used.card
  free : ∀ t ∈ T, N.Free t
  protect : ∀ t, C t → M.Free t → N.Free t
  clear : ∀ v ∈ M.starts x h, v ∉ T → v ∈ N.starts x h

theorem open_starts (ok : M.Valid x) (closed : M.Closed x h C) {T : Finset G}
    (starts : T ⊆ M.starts x h) (safe : ∀ t ∈ T, ¬ C t) :
    ∃ N c, Opened M N x h T C c := by
  obtain ⟨f,pair⟩ := pairing_exists ok h
  let S := M.holes.filter (fun s => f s ∈ T)
  have sub : S ⊆ M.holes := filter_subset _ _
  have image : S.image f = T := by
    refine Subset.antisymm (image_subset_iff.mpr (fun _ hs => (mem_filter.mp hs).2)) ?_
    intro t ht
    have mem := starts ht
    rw [← pair.image ok] at mem
    obtain ⟨s,hs,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,ht⟩,rfl⟩
  obtain ⟨N,c,run,work,holes⟩ := pair.change ok sub
  rw [image] at holes
  refine ⟨N,c,run,work,?_,?_,?_⟩
  · exact fun _ ht => mem_holes.mp (by rw [holes]; exact mem_union_right _ ht)
  · intro t keep free
    have old := mem_holes.mpr free
    have out : t ∉ S := fun hs =>
      safe _ (mem_filter.mp hs).2 ((closed.along (pair.reach old)).mpr keep)
    exact mem_holes.mp (by rw [holes]; exact mem_union_left _ (mem_sdiff.mpr ⟨old,out⟩))
  · intro v start out
    rcases run.vacancy ok (Or.inr start) with free | e
    · have mem := mem_holes.mpr free
      rw [holes] at mem
      have old := (mem_sdiff.mp ((mem_union.mp mem).resolve_right out)).1
      exact (run.isolated (mem_holes.mp old) start).2
    exact e

end ModularGame.Matching
