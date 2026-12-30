import ModularGame.Balls
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Small generating lists with many distinct short words

The greedy algorithm stores a table of signed sums, extending it by
two shifts only when a new difference is missing. Simultaneously
tracking the subset sums proves that fewer than w extensions suffice.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Flow

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {a g : G}
  {D C S T : Finset G} {j w : ℕ}

def update (S : Finset G) (v : G) := S ∪ shift S v ∪ shift S (-v)

inductive Select (C : Finset G) (a : G) : ℕ → Finset G → Finset G → Prop
  | start (ha : a ∈ C) : Select C a 0 {a} {0}
  | grow {g : G} {j : ℕ} {D S : Finset G} (p : Select C a j D S)
      (hg : g ∈ C) (miss : g-a ∉ S) :
      Select C a (j+1) (insert g D) (update S (g-a))

theorem Select.members (p : Select C a j D S) :
    a ∈ D ∧ D ⊆ C ∧ D.card ≤ j+1 := by
  induction p with
  | start ha => simp [ha]
  | grow _ hg _ ih =>
    exact ⟨mem_insert_of_mem ih.1,insert_subset hg ih.2.1,
      (card_insert_le _ _).trans (Nat.add_le_add_right ih.2.2 1)⟩

theorem Select.short (p : Select C a j D S) :
    ∀ v ∈ S, Ball D j v := by
  induction p with
  | start ha =>
    intro v hv
    rw [mem_singleton.mp hv]
    exact .zero
  | @grow g j D S p hg miss ih =>
    intro v hv
    have ha : a ∈ insert g D := mem_insert_of_mem p.members.1
    have old (u : G) (hu : u ∈ S) := (ih u hu).mono (subset_insert g D)
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h|h
      · exact (old _ h).pad ⟨a,ha⟩ (by omega)
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        exact .step (old u hu) (mem_insert_self _ _) ha
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      rw [neg_sub]
      exact .step (old u hu) ha (mem_insert_self _ _)

theorem Select.doubling (p : Select C a j D S) :
    ∃ T : Finset G, T.card = 2^j ∧ ∀ u ∈ T, ∀ v ∈ T, u-v ∈ S := by
  induction p with
  | start ha => exact ⟨{0},by simp,by simp⟩
  | @grow g j D S p hg miss ih =>
    obtain ⟨T,sz,pairs⟩ := ih
    have dis : Disjoint T (shift T (g-a)) := by
      apply disjoint_left.mpr
      intro u hu hit
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
      exact miss (by simpa using pairs _ hu _ hv)
    refine ⟨T ∪ shift T (g-a),?_,?_⟩
    · rw [card_union_of_disjoint dis,shift_card,sz,pow_succ,mul_two]
    intro u hu v hv
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · exact mem_union_left _ (mem_union_left _ (pairs _ hu _ hv))
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact mem_union_right _ (mem_image.mpr ⟨u-z,pairs _ hu _ hz,by abel⟩)
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨z-v,pairs _ hz _ hv,by abel⟩))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact mem_union_left _ (mem_union_left _ (by simpa using pairs _ hy _ hz))

variable [Fintype G]

theorem Select.complete {j : ℕ} {D S : Finset G} (p : Select C a j D S) (big : Fintype.card G < 2^w) :
    ∃ i E R, Select C a i E R ∧ i < w ∧ ∀ g ∈ C, g-a ∈ R := by
  obtain ⟨T,sz,_⟩ := p.doubling
  have bound : j < w := by
    have small : 2^j < 2^w := sz ▸ (card_le_univ T).trans_lt big
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp small
  by_cases done : ∀ g ∈ C, g-a ∈ S
  · exact ⟨j,D,S,p,bound,done⟩
  push Not at done
  obtain ⟨g,hg,miss⟩ := done
  exact Select.complete (.grow p hg miss) big
termination_by w-j
decreasing_by omega

def group (D : Finset G) : AddSubgroup G where
  carrier := ↑(reach D)
  zero_mem' := reach_zero _
  add_mem' := fun hv hw => reach_add hv hw
  neg_mem' := fun {v} hv => by
    change -v ∈ reach D
    rw [← zero_sub v]
    exact reach_sub (reach_zero _) hv

omit [DecidableEq G] in
theorem group_card (D : Finset G) : Nat.card (group D) = (reach D).card := by
  change Nat.card ↥(reach D) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem generators (ha : a ∈ C) (big : Fintype.card G < 2^w) :
    ∃ D ⊆ C, a ∈ D ∧ D.card ≤ w ∧ C.card ≤ (ball D w).card ∧
      (∀ g ∈ C, g-a ∈ group D) ∧ reach D = reach C ∧
      ∃ j S, Select C a j D S ∧ j < w ∧ ∀ g ∈ C, g-a ∈ S := by
  obtain ⟨j,D,S,p,lt,full⟩ := Select.complete (.start ha) big
  obtain ⟨mem,sub,count⟩ := p.members
  have cover (g : G) (hg : g ∈ C) : g-a ∈ ball D w :=
    mem_ball.mpr ((p.short _ (full g hg)).pad ⟨a,mem⟩ lt.le)
  have gen (g : G) (hg : g ∈ C) := ball_sub D w (cover g hg)
  refine ⟨D,sub,mem,by omega,?_,gen,reach_span sub ?_,j,S,p,lt,full⟩
  · rw [← shift_card C (-a)]
    apply card_le_card
    intro v hv
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
    rw [← sub_eq_add_neg]
    exact cover g hg
  · intro g hg h hh
    simpa using reach_sub (gen g hg) (gen h hh)

end ModularGame.Reserve
