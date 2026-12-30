import ModularGame.Pools

/-!
# Executing the occupied walks

Each first label takes over one old destination. The corresponding
old sources become holes. Each second label then gives an ordinary
insertion using its released source and a protected partner.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq I] [Fintype G]
  {S : State I G} {x : I → G} {A B : Finset I} {U : Finset G}
  {W : Finset (Step G)} {h : G} {m : ℕ}

theorem walk_transfer [Nonempty I] (ready : S.Ready x U m)
    (pools : Pools S.current x A B) (sub : W ⊆ S.active x (A.image x) ×ˢ B.image x)
    (inj : ∀ i, Set.InjOn (resource (G:=G) i) ↑W) (ends : Set.InjOn S.endpoint ↑W)
    (clear : ∀ j ∈ W, h-S.endpoint j ∈ U) :
    ∃ N c, Transfer S.current N x A B W.card c ∧ c ≤ Fintype.card G := by
  let t (j : Step G) := j.1.1
  let d (j : Step G) := j.1.1+j.1.2
  let v (j : Step G) := S.origin j.1
  let u (j : Step G) := h-S.endpoint j
  have hit (j : Step G) (hj : j ∈ W) := State.active_mem (mem_product.mp (sub hj)).1
  have ownerAt (j : Step G) (hj : j ∈ W) :
      owner S.current x (d j) = some (v j) := (hit j hj).2.2.2
  have left (j : Step G) (hj : j ∈ W) : resource 1 j ∈ A.image x := (hit j hj).2.1
  have right (j : Step G) (hj : j ∈ W) : resource 2 j ∈ B.image x := (mem_product.mp (sub hj)).2
  obtain ⟨i,ls,ii,xi⟩ := choose_indices left (inj 1)
  obtain ⟨l,rs,li,xl⟩ := choose_indices right (inj 2)
  have layer : Layer S.current x W i t d := by
    refine ⟨fun j hj mem => disjoint_left.mp pools.left mem (ls (mem_image_of_mem _ hj)),
      fun j hj => mem_holes.mp (ready.kept (hit j hj).1),?_,ii,inj 0,inj 3⟩
    intro j hj
    rw [xi j hj]
    rfl
  obtain ⟨P,install⟩ := layer.apply ready.ok
  have count := install.occupied ready.ok ownerAt
  have dis : Disjoint P.used (W.image l) := by
    apply disjoint_left.mpr
    intro b hb hb'
    rw [install.used] at hb
    rcases mem_union.mp hb with old | new
    · exact disjoint_left.mp pools.right (mem_filter.mp old).1 (rs hb')
    · exact disjoint_left.mp pools.separate (ls new) (rs hb')
  have partner (j : Step G) (hj : j ∈ W) : S.current.Free (u j) :=
    mem_holes.mp (ready.partners (clear _ hj))
  have freed (j : Step G) (hj : j ∈ W) : P.Free (u j) := by
    apply install.free
    · exact fun a ha eq => disjoint_left.mp ready.separate (clear _ hj)
        (show u j ∈ S.held from eq ▸ (show t a ∈ S.held from (hit a ha).1))
    · exact fun b hb => partner _ hj b (mem_filter.mp hb).1
  have distinct : Set.InjOn u ↑W :=
    fun _ hj _ hk eq => ends hj hk (sub_right_inj.mp eq)
  have different : Set.InjOn v ↑W := by
    intro j hj k hk eq
    have old := (owner_eq ready.ok).mp (ownerAt j hj)
    rw [eq] at old
    exact layer.ends hj hk (old.unique ready.ok ((owner_eq ready.ok).mp (ownerAt k hk)))
  have apart (j : Step G) (hj : j ∈ W) (k : Step G) (hk : k ∈ W) : u j ≠ v k := by
    obtain ⟨b,hb,src,_⟩ := (owner_eq ready.ok).mp (ownerAt k hk)
    exact fun eq => partner _ hj b hb (src.trans eq.symm)
  let action (j : Step G) : Triple I G := (l j,u j,v j)
  let D := W.image action
  have pack : Packed D := by
    intro a ha b hb ne
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    have diff : j ≠ k := fun eq => ne (congrArg action eq)
    exact ⟨fun e => diff (li hj hk e),fun e => diff (distinct hj hk e),
      apart j hj k hk,(apart k hk j hj).symm,fun e => diff (different hj hk e)⟩
  have prepared (a : Triple I G) (ha : a ∈ D) : P.Ready x h a := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    refine ⟨fun mem => disjoint_left.mp dis mem (mem_image_of_mem l hj),
      freed j hj,install.released ready.ok hj (ownerAt j hj),apart j hj j hj,?_⟩
    change h = x (l j) + u j + v j
    have eq : x (l j) = j.2 := xl j hj
    rw [eq]
    unfold u v State.endpoint
    abel
  have run := batch_exec (h:=h) install.valid D.toList D.nodup_toList
    (by simpa using pack) (by simpa using prepared)
  rw [toList_toFinset] at run
  obtain ⟨exec,slots,_⟩ := run
  have eq : indices D = W.image l := by
    unfold D indices
    rw [image_image]
    rfl
  rw [eq] at slots
  refine ⟨_,_,⟨exec.valid install.valid,?_,W.image i,ls,W.image l,rs,
    card_image_iff.mpr ii,card_image_le,P,_,filter_subset _ _,install.valid,
    install.used,install.old,exec,slots⟩,?_⟩
  · rw [slots,card_union_of_disjoint dis,count,card_image_iff.mpr li]
  · exact (batchWork_le install.valid pack prepared).trans install.valid.card_used_le

end ModularGame.Many
