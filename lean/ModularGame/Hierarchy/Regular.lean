import ModularGame.Hierarchy.Degree

/-!
# Splitting a balanced edge set of degree at most two

Add enough formal loops at each vertex to achieve degree two.
Hall's theorem selects a permutation of this padded multigraph.
Discarding its padding leaves a partial permutation. Removing
these edges from the original leaves another partial permutation.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Hierarchy

variable {J G : Type*} [DecidableEq G] {u v : J → G}
  {F P : Finset J} {a b x : G} {i : J}

def found (u v : J → G) (F : Finset J) (a b : G) :=
  ∃ i ∈ F, u i = a ∧ v i = b

def allowed (u v : J → G) (F : Finset J) (a b : G) :=
  found u v F a b ∨ (a=b ∧ freq F u a ≤ 1)

def pad (F : Finset J) (u : J → G) (x : G) := 2 - freq F u x

theorem padded (bound : ∀ x, freq F u x ≤ 2) (S : Finset G) :
    (F.filter (fun i => u i ∈ S)).card + (∑ x ∈ S, pad F u x) = S.card * 2 := by
  rw [← sum_card_fiberwise_eq_card_filter F S u,← sum_add_distrib]
  exact sum_const_nat (fun x _ => Nat.add_sub_of_le (bound x))

variable [Fintype G]

theorem Degree.hall (d : Degree u v F 2) (S : Finset G) :
    S.card ≤ (univ.filter (fun b => ∃ a ∈ S, allowed u v F a b)).card := by
  let T := univ.filter (fun b => ∃ a ∈ S, allowed u v F a b)
  have old : F.filter (fun i => u i ∈ S) ⊆ F.filter (fun i => v i ∈ T) := by
    intro i hi
    obtain ⟨mem,hit⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem,mem_filter.mpr ⟨mem_univ _,u i,hit,Or.inl ⟨i,mem,rfl,rfl⟩⟩⟩
  have loops : ∑ a ∈ S, pad F u a ≤ ∑ b ∈ T, pad F v b := by
    have same : ∑ a ∈ S, pad F u a = ∑ a ∈ S ∩ T, pad F v a := by
      have eq : ∑ a ∈ S, pad F u a = ∑ a ∈ S, pad F v a :=
        sum_congr rfl fun a _ => by rw [pad,pad,(d a).1]
      rw [eq]
      symm
      apply sum_subset inter_subset_left
      intro a ha out
      have high : ¬ freq F u a ≤ 1 := fun low =>
        out (mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,a,ha,Or.inr ⟨rfl,low⟩⟩⟩)
      rw [pad,← (d a).1]
      omega
    rw [same]
    exact sum_le_sum_of_subset inter_subset_right
  have bound := Nat.add_le_add (card_le_card old) loops
  rw [padded (fun x => (d x).2),padded (fun x => (d x).1.ge.trans (d x).2)] at bound
  exact Nat.le_of_mul_le_mul_right bound (by decide)

theorem Degree.permute (d : Degree u v F 2) :
    ∃ f : G → G, Function.Injective f ∧ ∀ x, allowed u v F x (f x) :=
  (Fintype.all_card_le_filter_rel_iff_exists_injective (allowed u v F)).mp d.hall

variable [DecidableEq J] [Nonempty J]

theorem Degree.first (d : Degree u v F 2) :
    ∃ P ⊆ F, Closed u v P ∧ ∀ x, freq F u x ≤ freq P u x+1 := by
  obtain ⟨f,inj,ok⟩ := d.permute
  let S := univ.filter (fun x => found u v F x (f x))
  have miss (x : G) (hx : x ∉ S) : x = f x ∧ freq F u x ≤ 1 :=
    (ok x).resolve_left (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  have fix : S.image f = S := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective S inj).ge
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_contra out
    exact out ((inj (miss _ out).1) ▸ hx)
  have line (x : G) : ∃ i, x ∈ S → i ∈ F ∧ u i = x ∧ v i = f x := by
    by_cases h : x ∈ S
    · obtain ⟨i,hi,hu,hv⟩ := (mem_filter.mp h).2
      exact ⟨i,fun _ => ⟨hi,hu,hv⟩⟩
    exact ⟨Classical.arbitrary J,fun hit => (h hit).elim⟩
  choose e he using line
  let P := S.image e
  have left : P.image u = S := by
    rw [show P = S.image e from rfl,image_image]
    exact (image_congr (fun x hx => (he x hx).2.1 : ∀ x ∈ S, (u ∘ e) x = id x)).trans image_id
  have right : P.image v = S := by
    rw [show P = S.image e from rfl,image_image]
    exact (image_congr (fun x hx => (he x hx).2.2 : ∀ x ∈ S, (v ∘ e) x = f x)).trans fix
  have le : P.card ≤ S.card := card_image_le
  have one : Set.InjOn u ↑P := card_image_iff.mp
    (le_antisymm card_image_le (by rw [left]; exact le))
  have two : Set.InjOn v ↑P := card_image_iff.mp
    (le_antisymm card_image_le (by rw [right]; exact le))
  refine ⟨P,?_,Closed.make one two (left.trans right.symm),?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (he x hx).1
  intro x
  by_cases hx : x ∈ S
  · have pos := freq_pos.mpr (show x ∈ P.image u by rwa [left])
    have := (d x).2
    omega
  exact (miss x hx).2.trans (Nat.le_add_left _ _)

theorem Degree.split (d : Degree u v F 2) :
    ∃ P ⊆ F, Closed u v P ∧ Closed u v (F \ P) := by
  obtain ⟨P,sub,first,left⟩ := d.first
  refine ⟨P,sub,first,?_⟩
  intro x
  have := degree_diff sub u x
  have := degree_diff sub v x
  have := (first x).1
  have := (d x).1
  have := left x
  omega

end ModularGame.Hierarchy
