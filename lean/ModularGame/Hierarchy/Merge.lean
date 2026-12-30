import ModularGame.Hierarchy.Regular

/-!
# Merging two thin paths at a common endpoint

Close the concatenation with an artificial edge and split it into
two partial permutations. The part containing the artificial edge
continues to the parent after that edge is removed. All other
edges are a closed batch at the current block.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

variable {J G : Type*} [DecidableEq G] [DecidableEq J] {u v : J → G}
  {F P Q : Finset J} {a b c x : G} {i : J}

def label (u : J → G) (a : G) : Option J → G
  | none => a
  | some i => u i

def close (F : Finset J) := insert (none : Option J) (F.image some)

theorem none_mem (F : Finset J) : none ∈ close F := mem_insert_self _ _

theorem some_mem : some i ∈ close F ↔ i ∈ F := by simp [close]

theorem some_count (u : J → G) (a x : G) (F : Finset J) :
    freq (F.image some) (label u a) x = freq F u x := by
  rw [freq,card_filter,sum_image (show Set.InjOn (some : J → Option J) ↑F from fun _ _ _ _ eq => Option.some.inj eq),
    freq,card_filter]
  rfl

theorem close_count (u : J → G) (a x : G) (F : Finset J) :
    freq (close F) (label u a) x = freq F u x + mark a x := by
  have dis : Disjoint (F.image some) ({none} : Finset (Option J)) := by simp
  rw [show close F = F.image some ∪ {none} by simp [close],degree_union dis,
    some_count,singleton]
  rfl

theorem open_set {A : Finset (Option J)} (sub : A ⊆ close F) (out : none ∉ A) :
    ∃ R ⊆ F, A = R.image some ∧ close F \ A = close (F \ R) := by
  let R := F.filter (fun i => some i ∈ A)
  have eq : A = R.image some := by
    ext z
    cases z with
    | none => simp [out]
    | some i =>
      have hit : some i ∈ A → i ∈ F := fun h => some_mem.mp (sub h)
      simp [R,and_iff_right_of_imp hit]
  refine ⟨R,filter_subset _ _,eq,?_⟩
  rw [eq]
  ext z
  cases z <;> simp [close]

theorem Closed.project {R : Finset J}
    (c : Closed (label u a) (label v b) (R.image some)) : Closed u v R := by
  intro x
  simpa only [some_count] using c x

theorem Closed.remove {R : Finset J}
    (c : Closed (label u b) (label v a) (close R)) : Path u v a b R := by
  constructor
  · intro x
    simpa only [close_count] using (c x).1
  intro x
  simpa only [close_count] using (c x).2

theorem joint (left : Path u v a b P) (right : Path u v b c Q)
    (apart : Disjoint P Q) :
    Degree (label u c) (label v a) (close (P ∪ Q)) 2 := by
  intro x
  rw [close_count,close_count,degree_union apart,degree_union apart]
  have := left.balance x
  have := right.balance x
  have := left.cap x
  have := right.cap x
  omega

variable [Fintype G]

theorem Degree.without {A : Finset (Option J)} {u v : Option J → G}
    (d : Degree u v A 2) :
    ∃ B ⊆ A, none ∉ B ∧ Closed u v B ∧ Closed u v (A \ B) := by
  obtain ⟨B,sub,first,last⟩ := d.split
  by_cases hit : none ∈ B
  · exact ⟨A \ B,sdiff_subset,fun h => (mem_sdiff.mp h).2 hit,last,
      by rwa [Finset.sdiff_sdiff_eq_self sub]⟩
  exact ⟨B,sub,hit,first,last⟩

theorem merge (left : Path u v a b P) (right : Path u v b c Q)
    (apart : Disjoint P Q) :
    ∃ R ⊆ P ∪ Q, Closed u v R ∧ Path u v a c ((P ∪ Q) \ R) := by
  obtain ⟨A,sub,out,first,last⟩ := (joint left right apart).without
  obtain ⟨R,inside,eq,diff⟩ := open_set sub out
  rw [eq] at first
  rw [diff] at last
  exact ⟨R,inside,first.project,last.remove⟩

end ModularGame.Hierarchy
