import ModularGame.Long.Cull

/-!
# Shared initial packets in the two continuation constructions

A selected path has a unique packet of origin. Restricting the
draws along that injection can only decrease the number of visits
and the load of every packet resource.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Long
open Samples Matching Flow.Split

variable {α G I J R : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype J] [DecidableEq α]
  {M : Matching I G} {x : I → G} {σ : Equiv.Perm G} {h : G}
  {X Y Z : Finset I} {U : Finset G} {Q j d : ℕ}

def ticket (X Z : Finset I) (B : R → Finset I) (j : ℕ) (D : Finset I) :=
  ∃ A ⊆ X, A.card ≤ j+1 ∧ ∃ v ∈ Z, ∃ b, D ⊆ insert v (A ∪ B b)

structure Supply (M : Matching I G) (x : I → G) (X Y Z : Finset I) : Prop where
  ok : M.Valid x
  distinct : Set.InjOn x (↑X : Set I)
  left : Disjoint X Y
  right : Disjoint (X ∪ Y) Z
  free : Disjoint M.used (X ∪ Y ∪ Z)

def entry (x : I → G) (Z : Finset I) (v : ↥(Z.image x)) :=
  Classical.choose (mem_image.mp v.property)

omit [Fintype G] in
theorem Supply.last (a : Supply M x X Y Z) : Last x (X ∪ Y) Z (entry x Z) :=
  ⟨a.right,fun v => (Classical.choose_spec (mem_image.mp v.property)).2,
    fun v => (Classical.choose_spec (mem_image.mp v.property)).1⟩

omit [DecidableEq G] [Fintype G] [AddCommGroup G] [DecidableEq α] in
theorem labels_size (f : α → I) (e : Packet α j) : (labels f e).card ≤ j+1 :=
  card_image_le.trans (by simp)

omit [Fintype G] [DecidableEq α] in
theorem visits_size (σ : Equiv.Perm G) (y : α → G) (t : G) (e : Packet α j) :
    (initialVisits σ y t e).card ≤ j+1 :=
  card_image_le.trans (by simp)

theorem labels_sub (e : Packet ↥X j) : labels Subtype.val e ⊆ X := by
  intro i hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  exact (e v).property

def firstTags (u : G) (e : Packet α j) := (univ.image e).disjSum {u}

omit [DecidableEq G] [Fintype G] [AddCommGroup G] in
theorem first_size (u : G) (e : Packet α j) : (firstTags u e).card ≤ j+2 := by
  rw [firstTags,card_disjSum,card_singleton]
  exact Nat.add_le_add_right (card_image_le.trans (by simp)) _

omit [DecidableEq G] [DecidableEq α] [Fintype G] [AddCommGroup G] in
theorem first_disjoint {u v : G} {e l : Packet ↥X j}
    (dis : Disjoint (firstTags u e) (firstTags v l)) :
    u ≠ v ∧ Disjoint (labels Subtype.val e) (labels Subtype.val l) := by
  constructor
  · intro eq
    exact disjoint_left.mp dis (inr_mem_disjSum.mpr (mem_singleton_self _))
      (inr_mem_disjSum.mpr (mem_singleton.mpr eq))
  apply disjoint_left.mpr
  intro i a b
  obtain ⟨s,_,rfl⟩ := mem_image.mp a
  obtain ⟨t,_,eq⟩ := mem_image.mp b
  exact disjoint_left.mp dis (inl_mem_disjSum.mpr (mem_image_of_mem e (mem_univ s)))
    (inl_mem_disjSum.mpr (mem_image.mpr ⟨t,mem_univ _,Subtype.ext eq⟩))

variable {y : α → G} {z : Draws α U Q j} {job : J → Index U Q}

omit [Fintype G] in
theorem first_cap (load : Low (uses U Q j σ y h) d z) (inj : Function.Injective job) (v : α ⊕ G) :
    (crowd (fun i => firstTags (h-(job i).1.val) (z (job i))) v).card ≤ d := by
  let A (i : Index U Q) := uses U Q j σ y h v i (z i)
  have size : (univ.filter A).card ≤ d := by
    have eq : ((univ.filter A).card:ℝ) = Samples.load (uses U Q j σ y h) z v := by
      simp [A,Samples.load,flag]
    exact Nat.cast_le.mp (eq.trans_le (load v))
  apply le_trans _ size
  apply card_le_card_of_injOn job _ inj.injOn
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hit := (mem_filter.mp hi).2
  cases v with
  | inl a =>
    obtain ⟨t,_,eq⟩ := mem_image.mp (inl_mem_disjSum.mp hit)
    exact ⟨t,eq⟩
  | inr v => exact ⟨0,(mem_singleton.mp (inr_mem_disjSum.mp hit)).symm⟩

omit [Fintype G] [DecidableEq α] in
theorem first_count (σ : Equiv.Perm G) (y : α → G) (h : G) (z : Draws α U Q j)
    (inj : Function.Injective job) (w : G) :
    ((crowd (fun i => initialVisits σ y (h-(job i).1.val) (z (job i))) w).card:ℝ) ≤
      weights (sample U Q (touch σ y j) h) z w := by
  let seen (i : Index U Q) := initialVisits σ y (h-i.1.val) (z i)
  have le := crowd_mono (big:=seen) (small:=seen ∘ job) inj (fun _ => Subset.rfl) w
  apply (Nat.cast_le.mpr le).trans
  unfold weights
  unfold crowd
  rw [← sum_boole]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  by_cases a : ∃ t, visit σ y (h-i.1.val) (z i) t = w <;> simp [seen,initialVisits,sample,touch,flag,a]

omit [Fintype G] [AddCommGroup G] in
theorem union_count {a b : J → Finset G} {m n : G → ℝ}
    (left : ∀ w, ((crowd a w).card:ℝ) ≤ m w)
    (right : ∀ w, ((crowd b w).card:ℝ) ≤ n w) (w : G) :
    ((crowd (fun i => a i ∪ b i) w).card:ℝ) ≤ m w + n w := by
  have sub : crowd (fun i => a i ∪ b i) w ⊆ crowd a w ∪ crowd b w := by
    intro i hi
    rcases mem_union.mp (mem_filter.mp hi).2 with x | y
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,x⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y⟩)
  apply le_trans _ (add_le_add (left w) (right w))
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

end ModularGame.Long
