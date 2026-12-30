import ModularGame.Template.Axis
import ModularGame.Hierarchy.Finish

/-!
# Core trajectories, visit counts and injectivity

Every time slice is a permutation. A binary decomposition of each
trajectory separates closed parts from a remaining path. Any closed
part meeting a target permits a local change. In the other case
the path inherits every visit, even when it contains extra cycles.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G I : Type*} [DecidableEq G] [AddCommGroup G]
  {σ : Equiv.Perm G} {D : ℕ} {x : I → ℕ → G}
  {B : Finset G} {a : Core I G}

def path (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (a : Core I G) :=
  trajectory σ (x a.1) D a.2

def points (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (a : Core I G) :=
  (range (D+1)).image (path σ x D a)

def visits (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (B : Finset G)
    (a : Core I G) := weight (visit B (path σ x D a)) (range D)

omit [DecidableEq G] in
theorem initial (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (a : Core I G) :
    path σ x D a 0 = a.2 := rfl

theorem point_count (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (a : Core I G) :
    (points σ x D a).card ≤ D+1 :=
  card_image_le.trans (card_range _).le

theorem visits_le (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (B : Finset G)
    (a : Core I G) : visits σ x D B a ≤ D := by
  unfold visits weight visit
  rw [← card_filter]
  exact (card_filter_le _ _).trans (card_range _).le

theorem sub_points {Q : Block} (sub : Q ⊆ range D) :
    touched (path σ x D a) Q ⊆ points σ x D a := by
  intro v hv
  rcases mem_union.mp hv with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (sub hi))))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (sub hi))))

theorem initial_mem (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (a : Core I G) :
    a.2 ∈ points σ x D a :=
  mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩

variable [Fintype I]

theorem through_points (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ)
    (A : Finset (Core I G)) : Through A (points σ x D) (D+1) := by
  intro v
  let f (z : I × ℕ) : Core I G := (z.1,(advance σ (x z.1) D z.2).symm v)
  have sub : A.filter (fun a => v ∈ points σ x D a) ⊆
      (univ ×ˢ range (D+1)).image f := by
    intro a ha
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_filter.mp ha).2
    exact mem_image.mpr ⟨(a.1,i),mem_product.mpr ⟨mem_univ _,hi⟩,
      Prod.ext rfl ((advance σ (x a.1) D i).symm_apply_eq.mpr eq.symm)⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_product,card_univ,card_range]

variable [Fintype G]

theorem total_visits (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (B : Finset G) :
    ∑ a, visits σ x D B a = Fintype.card I*(D*B.card) := by
  rw [Fintype.sum_prod_type]
  simp only [visits,path,visit_total,sum_const,card_univ,smul_eq_mul]

omit [Fintype I] in
theorem class_cap [DecidableEq I] {A : Finset (Core I G)} {H : ℕ}
    (hi : ∀ a ∈ A, H ≤ visits σ x D B a) (i : I) :
    (byIndex A i).card * H ≤ D*B.card := by
  let S := byIndex A i
  have inj : Set.InjOn Prod.snd (↑S : Set (Core I G)) :=
    fun _ ha _ hb eq => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  have sub : ∑ a ∈ S, visits σ x D B a ≤ D*B.card := by
    rw [← visit_total σ (x i) D B]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (S.image Prod.snd)))
    rw [sum_image inj]
    apply sum_le_sum
    intro a ha
    rw [visits,path,(mem_filter.mp ha).2]
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum fun a ha => hi a (mem_filter.mp ha).1).trans sub

omit [Fintype I] in
theorem split_walk (σ : Equiv.Perm G) (x : I → ℕ → G) (D : ℕ) (B : Finset G)
    (a : Core I G) :
    let p := path σ x D a
    (∃ Q ⊆ range D, Closed p (head p) Q ∧ 0 < weight (visit B p) Q) ∨
    (∃ Q ⊆ range D, (∃ b, Path p (head p) a.2 b Q) ∧
                    weight (visit B p) Q = visits σ x D B a) := by
  intro p
  let k := Nat.log 2 D+1
  have size : D ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le
  obtain ⟨t,run⟩ := build (padded_trajectory σ (x a.1) D a.2) 0 k
  change Build D p 0 k t at run
  by_cases some : ∃ Q ⊆ range D, Closed p (head p) Q ∧ 0 < weight (visit B p) Q
  · exact Or.inl some
  have none (i : ℕ) (hi : i ∈ range (k+1)) :
      total (t.row i) (weight (visit B p)) = 0 := by
    rw [← lookup_sum]
    apply sum_eq_zero
    intro j hj
    obtain ⟨closed,sub,_⟩ := run.locality (Nat.le_of_lt_succ (mem_range.mp hi)) (lookup_mem (mem_range.mp hj))
    rw [segment_root size] at sub
    exact Nat.eq_zero_of_not_pos fun pos => some ⟨_,sub,closed,pos⟩
  have account := run.account (visit B p)
  have sub := run.sub
  rw [segment_root size] at account sub
  rw [sum_eq_zero none,zero_add] at account
  exact Or.inr ⟨t.pass,sub,⟨_,run.path⟩,account⟩

end ModularGame.Template
