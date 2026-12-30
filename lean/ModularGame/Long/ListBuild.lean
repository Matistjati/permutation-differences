import ModularGame.Long.Front

/-!
# Turning sampled prefix lengths into replacement paths
-/
open Finset
noncomputable section
namespace ModularGame.Long.ListWalk
open Samples Matching Flow.Split

variable {α β G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {σ : Equiv.Perm G}
  {t v : G} {X Y Z : Finset I} {V W : Finset G} {j r k : ℕ}
  {l : ℕ → I} {B : β → Finset I} {g : β → ℕ → I}

def suffix (σ : Equiv.Perm G) (v : G) (l : ℕ → G) (r : ℕ) :=
  univ.image (fun i : Fin (r+1) => path σ l i.val v)

omit [Fintype G] in
theorem suffix_size (σ : Equiv.Perm G) (v : G) (l : ℕ → G) (r : ℕ) :
    (suffix σ v l r).card ≤ r+1 :=
  card_image_le.trans (by simp)

theorem follow (ext : Extends M x σ) (prior : Line M x σ t (σ.symm v) X V)
    (fresh : Disjoint X ((range r).image l))
    (inj : Set.InjOn l ↑(range r))
    (live : ∀ i ≤ r, path σ (x ∘ l) i v ∉ M.vacant x) (le : k ≤ r) :
    Line M x σ t (σ.symm (path σ (x ∘ l) k v)) (X ∪ (range k).image l)
      (V ∪ suffix σ v (x ∘ l) r) := by
  induction k with
  | zero =>
    exact prior.mono subset_union_left subset_union_left
  | succ k ih =>
    have inside : k ∈ range r := mem_range.mpr le
    have old := ih ((Nat.le_succ k).trans le)
    have unused : l k ∉ X ∪ (range k).image l := by
      intro hit
      rcases mem_union.mp hit with used | dup
      · exact disjoint_left.mp fresh used (mem_image_of_mem _ inside)
      obtain ⟨i,hi,eq⟩ := mem_image.mp dup
      have lt := mem_range.mp hi
      exact lt.ne (inj (mem_range.mpr (lt.trans_le (by omega))) inside eq)
    have step : σ.symm (path σ (x ∘ l) k v) + x (l k) =
        path σ (x ∘ l) (k+1) v := rfl
    apply (old.advance ext unused step (live _ le)).mono
    · rw [range_add_one,image_insert,union_insert]
    exact insert_subset (mem_union_right _ (mem_image.mpr
      ⟨⟨k+1,by omega⟩,mem_univ _,rfl⟩)) Subset.rfl

structure Lists (Y : Finset I) (B : β → Finset I) (g : β → ℕ → I) (r : ℕ) : Prop where
  inside : ∀ b, (range r).image (g b) ⊆ B b
  available : ∀ b, B b ⊆ Y
  simple : ∀ b, Set.InjOn (g b) ↑(range r)
  apart : ∀ a b, a ≠ b → Disjoint (B a) (B b)

def project (x : I → G) (g : β → ℕ → I) (b : β) := x ∘ g b

theorem Lists.walk (a : Lists Y B g r) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (sub : M.vacant x ⊆ W) {z : Draw ↥X β j r}
    (alive : valid W σ (values x X) (project x g) t z) :
    let y := values x X
    let l := project x g z.1
    let v := endpoint σ y t j z.2.2
    Line M x σ t (σ.symm (dest σ y t z.2.2 l z.2.1.val))
      (labels Subtype.val z.2.2 ∪ B z.1)
      (initialVisits σ y t z.2.2 ∪ suffix σ v l r) := by
  intro y l v
  have prior := packet (f:=Subtype.val) ext Subtype.val_injective
    (fun _ => rfl) sub alive.1 (alive.2 0 (Nat.zero_le _))
  have fresh := s.left.mono (labels_sub z.2.2) ((a.inside z.1).trans (a.available z.1))
  have live (i : ℕ) (hi : i ≤ r) : path σ (x ∘ g z.1) i v ∉ M.vacant x :=
    fun h => alive.2 i hi (sub h)
  have size := z.2.1.isLt
  have le : z.2.1.val ≤ r := by omega
  apply (follow ext prior fresh (a.simple z.1) live le).mono _ Subset.rfl
  exact union_subset_union Subset.rfl
    ((image_mono _ (range_mono le)).trans (a.inside z.1))

end ModularGame.Long.ListWalk
