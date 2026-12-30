import ModularGame.FreeRecords

/-!
# Installing a set of first labels at collected holes

Keep precisely the old occurrences whose destinations are not being
used. Any previously occupied destination that is taken over releases
its old source for the second exchange. Protected partners stay free.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching

variable {G I J : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq I]
  {M N : Matching I G} {x : I → G} {W : Finset J} {i : J → I} {d t : J → G}

def retain (M : Matching I G) (x : I → G) (W : Finset J) (d : J → G) :=
  M.used.filter fun b => M.dest x b ∉ W.image d

structure Layer (M : Matching I G) (x : I → G) (W : Finset J)
    (i : J → I) (t d : J → G) : Prop where
  fresh : ∀ j ∈ W, i j ∉ M.used
  clear : ∀ j ∈ W, M.Free (t j)
  label : ∀ j ∈ W, t j + x (i j) = d j
  indices : Set.InjOn i ↑W
  starts : Set.InjOn t ↑W
  ends : Set.InjOn d ↑W

structure Installed (M N : Matching I G) (x : I → G) (W : Finset J)
    (i : J → I) (t d : J → G) : Prop extends Layer M x W i t d where
  valid : N.Valid x
  used : N.used = retain M x W d ∪ W.image i
  old : ∀ b ∈ retain M x W d, N.src b = M.src b
  placed : ∀ j ∈ W, N.src (i j) = t j

omit [DecidableEq G] [AddCommGroup G] in
theorem combine {K : Finset I} {f g : I → G} {u : J → G}
    (keep : ∀ b ∈ K, g b = f b) (add : ∀ j ∈ W, g (i j) = u j)
    (fi : Set.InjOn f ↑K) (ui : Set.InjOn u ↑W) (avoid : ∀ b ∈ K, ∀ j ∈ W, f b ≠ u j) :
    Set.InjOn g (↑(K ∪ W.image i) : Set I) := by
  intro b hb c hc eq
  rcases mem_union.mp hb with first | first <;> rcases mem_union.mp hc with second | second
  · rw [keep _ first,keep _ second] at eq
    exact fi first second eq
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp second
    rw [keep _ first,add _ hj] at eq
    exact (avoid _ first _ hj eq).elim
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp first
    rw [add _ hj,keep _ second] at eq
    exact (avoid _ second _ hj eq.symm).elim
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp first
    obtain ⟨l,hl,rfl⟩ := mem_image.mp second
    rw [add _ hj,add _ hl] at eq
    exact congrArg i (ui hj hl eq)

theorem Layer.apply [Nonempty J] (a : Layer M x W i t d) (ok : M.Valid x) :
    ∃ N, Installed M N x W i t d := by
  let N : Matching I G := ⟨retain M x W d ∪ W.image i,fun b =>
    if b ∈ M.used then M.src b else t (Function.invFunOn i ↑W b)⟩
  have kept (b : I) (hb : b ∈ retain M x W d) : N.src b = M.src b :=
    ite_eq_left (mem_filter.mp hb).1
  have placed (j : J) (hj : j ∈ W) : N.src (i j) = t j := by
    simp only [N,ite_eq_right (a.fresh _ hj),a.indices.leftInvOn_invFunOn hj]
  have sub : (↑(retain M x W d) : Set I) ⊆ ↑M.used := filter_subset _ _
  refine ⟨N,a,⟨?_,?_⟩,rfl,kept,placed⟩
  · exact combine kept placed (ok.left.mono sub) a.starts
      (fun b hb j hj => a.clear j hj b (sub hb))
  · have old (b : I) (hb : b ∈ retain M x W d) : N.dest x b = M.dest x b := by
      rw [dest,dest,kept _ hb]
    have added (j : J) (hj : j ∈ W) : N.dest x (i j) = d j := by
      rw [dest,placed _ hj,a.label _ hj]
    exact combine old added (ok.right.mono sub) a.ends
      (fun _ hb j hj eq => (mem_filter.mp hb).2 (mem_image.mpr ⟨j,hj,eq.symm⟩))

theorem Installed.count (a : Installed M N x W i t d) :
    N.used.card = (retain M x W d).card + W.card := by
  have dis : Disjoint (retain M x W d) (W.image i) := by
    apply disjoint_left.mpr
    intro b hb h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact a.fresh _ hj (mem_filter.mp hb).1
  rw [a.used,card_union_of_disjoint dis,card_image_iff.mpr a.indices]

theorem Installed.vacant (a : Installed M N x W i t d) (ok : M.Valid x)
    (clear : ∀ j ∈ W, owner M x (d j) = none) : N.used.card = M.used.card + W.card := by
  have keep : retain M x W d = M.used := by
    apply filter_true_of_mem
    intro b hb h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have occ : owner M x (d j) = some (M.src b) := (owner_eq ok).mpr ⟨b,hb,rfl,e.symm⟩
    rw [clear j hj] at occ
    contradiction
  rw [a.count,keep]

theorem Installed.occupied (a : Installed M N x W i t d) (ok : M.Valid x)
    {v : J → G} (taken : ∀ j ∈ W, owner M x (d j) = some (v j)) :
    N.used.card = M.used.card := by
  let R := M.used.filter fun b => M.dest x b ∈ W.image d
  have eq : R.image (M.dest x) = W.image d := by
    ext z
    constructor
    · intro hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hb).2
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨b,hb,_,e⟩ := (owner_eq ok).mp (taken _ hj)
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,mem_image.mpr ⟨j,hj,e.symm⟩⟩,e⟩
  have inj := ok.right.mono (show (↑R : Set I) ⊆ ↑M.used from filter_subset _ _)
  have size := congrArg Finset.card eq
  rw [card_image_iff.mpr inj,card_image_iff.mpr a.ends] at size
  rw [a.count,← size,add_comm]
  exact card_filter_add_card_filter_not (s:=M.used) (fun b => M.dest x b ∈ W.image d)

theorem Installed.free (a : Installed M N x W i t d) {u : G} (away : ∀ j ∈ W, t j ≠ u)
    (no : ∀ b ∈ retain M x W d, M.src b ≠ u) : N.Free u := by
  intro b hb eq
  rw [a.used] at hb
  rcases mem_union.mp hb with old | new
  · rw [a.old _ old] at eq
    exact no b old eq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp new
  rw [a.placed _ hj] at eq
  exact away j hj eq

theorem Installed.released (a : Installed M N x W i t d) (ok : M.Valid x)
    {j : J} (hj : j ∈ W) {v : G} (taken : owner M x (d j) = some v) : N.Free v := by
  obtain ⟨b,hb,src,dest⟩ := (owner_eq ok).mp taken
  refine a.free (fun l hl e => a.clear l hl b hb (src.trans e.symm)) ?_
  intro c hc eq
  have same := ok.left (mem_filter.mp hc).1 hb (eq.trans src.symm)
  exact (mem_filter.mp hc).2 (mem_image.mpr ⟨j,hj,by rw [same,dest]⟩)

end ModularGame.Many
