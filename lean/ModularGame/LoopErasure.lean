import ModularGame.Offers

/-!
# Erasing loops while appending one step at a time

If the next source is already on the path, truncate the path at
its earlier visit. The resulting replacement list uses no additional
occurrences and its last source is preserved.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {I G : Type*} [AddCommGroup G] {M : Matching I G}
  {x y : I → G} {t v w : G} {i a : I} {L K : List I} {f : I → I}

theorem snoc (walk : M.Route x y t L v) (used : i ∈ M.used) (step : v + y i = M.dest x i) :
    M.Route x y t (L ++ [i]) (M.src i) := by
  induction walk with
  | done => exact .link used step (.done _)
  | link old eq _ ih => exact .link old eq (ih step)

theorem truncate (walk : M.Route x y t L v) (hit : i ∈ L) :
    ∃ K, K.Sublist L ∧ M.Route x y t K (M.src i) := by
  induction walk with
  | done => simp at hit
  | @link a t v L used step _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨[i],List.Sublist.cons_cons _ (List.nil_sublist _),.link used step (.done _)⟩
    obtain ⟨K,sub,route⟩ := ih rest
    exact ⟨a :: K,sub.cons_cons _,.link used step route⟩

variable [DecidableEq I]

structure Reduced (M : Matching I G) (x : I → G) (t v : G) (L : List I) (f : I → I) :
    Prop where
  walk : M.Route x (x ∘ f) t L v
  clear : ∀ i ∈ L, M.src i ≠ t
  simple : L.Nodup
  inj : Set.InjOn f ↑L.toFinset

theorem reduced_nil (M : Matching I G) (x : I → G) (t : G) : Reduced M x t t [] id :=
  ⟨.done _,by simp,by simp,Function.injective_id.injOn⟩

theorem Reduced.restrict (p : Reduced M x t v L f) (sub : K.Sublist L)
    (walk : M.Route x (x ∘ f) t K w) : Reduced M x t w K f := by
  refine ⟨walk,fun _ hi => p.clear _ (sub.subset hi),p.simple.sublist sub,p.inj.mono ?_⟩
  exact fun _ h => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h))

theorem Reduced.snoc (p : Reduced M x t v L f)
    (used : i ∈ M.used) (step : v + x a = M.dest x i)
    (fresh : ∀ k ∈ L, f k ≠ a) (new : i ∉ L) (diff : M.src i ≠ t) :
    Reduced M x t (M.src i) (L ++ [i]) (Function.update f i a) := by
  have off (k : I) (hk : k ∈ L) : Function.update f i a k = f k :=
    Function.update_of_ne (fun eq : k = i => new (eq ▸ hk)) _ _
  have walk : M.Route x (x ∘ Function.update f i a) t L v :=
    reassign_route p.walk (fun k hk => congrArg x (off k hk))
  refine ⟨Virtual.snoc walk used (by simpa using step),?_,?_,?_⟩
  · intro k hk
    rcases List.mem_append.mp hk with old | last
    · exact p.clear k old
    rwa [List.mem_singleton.mp last]
  · simp [List.nodup_append,p.simple]
    exact fun k hk eq => new (eq ▸ hk)
  intro j hj k hk eq
  simp only [mem_coe,List.mem_toFinset,List.mem_append,List.mem_singleton] at hj hk
  rcases hj with oldj | rfl <;> rcases hk with oldk | rfl
  · rw [off j oldj,off k oldk] at eq
    exact p.inj (List.mem_toFinset.mpr oldj) (List.mem_toFinset.mpr oldk) eq
  · rw [off j oldj,Function.update_self] at eq
    exact (fresh j oldj eq).elim
  · rw [Function.update_self,off k oldk] at eq
    exact (fresh k oldk eq.symm).elim
  rfl

theorem Reduced.extend (p : Reduced M x t v L f)
    (used : i ∈ M.used) (step : v + x a = M.dest x i) (fresh : ∀ k ∈ L, f k ≠ a) :
    ∃ K g, Reduced M x t (M.src i) K g ∧ K.length ≤ L.length+1 ∧
      ∀ k ∈ K, (k=i ∧ g k=a) ∨ (k ∈ L ∧ g k=f k) := by
  by_cases same : M.src i = t
  · rw [same]
    exact ⟨[],id,reduced_nil _ _ _,by simp,by simp⟩
  by_cases hit : i ∈ L
  · obtain ⟨K,sub,walk⟩ := truncate p.walk hit
    exact ⟨K,f,p.restrict sub walk,sub.length_le.trans (Nat.le_succ _),
      fun _ hk => Or.inr ⟨sub.subset hk,rfl⟩⟩
  refine ⟨_,_,p.snoc used step fresh hit same,by simp,?_⟩
  intro k hk
  rcases List.mem_append.mp hk with old | last
  · exact Or.inr ⟨old,Function.update_of_ne (fun eq : k = i => hit (eq ▸ old)) _ _⟩
  rw [List.mem_singleton.mp last]
  exact Or.inl ⟨rfl,Function.update_self _ _ _⟩

end ModularGame.Virtual
