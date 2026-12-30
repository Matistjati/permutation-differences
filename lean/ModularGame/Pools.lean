import ModularGame.FirstLayer
import ModularGame.Batch

/-!
# Disjoint pools of occurrences and the update certificate

Each value occurs once within either pool. A value may occur once
in each. The certificate records a first replacement preserving the
sources of all retained occurrences followed by a trace of ordinary
insertions.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching

variable {G I J : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq I]
  {M N P : Matching I G} {x : I → G} {A B : Finset I} {j c : ℕ}

structure Pools (M : Matching I G) (x : I → G) (A B : Finset I) : Prop where
  separate : Disjoint A B
  left : Disjoint M.used A
  right : Disjoint M.used B
  labelsA : Set.InjOn x ↑A
  labelsB : Set.InjOn x ↑B

structure Transfer (M N : Matching I G) (x : I → G) (A B : Finset I) (j c : ℕ) : Prop where
  valid : N.Valid x
  size : N.used.card = M.used.card + j
  witness : ∃ L ⊆ A, ∃ R ⊆ B, L.card = j ∧ R.card ≤ j ∧
    ∃ (P : Matching I G) (K : Finset I), K ⊆ M.used ∧ P.Valid x ∧ P.used = K ∪ L ∧
      (∀ b ∈ K, P.src b = M.src b) ∧ Exec x P N c ∧ N.used = P.used ∪ R

omit [DecidableEq G] in
theorem Transfer.loss (pools : Pools M x A B) (a : Transfer M N x A B j c) :
    A.card ≤ (A \ N.used).card + j ∧ B.card ≤ (B \ N.used).card + j := by
  obtain ⟨L,ls,R,rs,left,right,P,K,sub,_,used,_,_,last⟩ := a.witness
  have eq : N.used = K ∪ L ∪ R := by rw [last,used]
  have la : A ∩ N.used ⊆ L := by
    intro b hb
    obtain ⟨mem,hit⟩ := mem_inter.mp hb
    rw [eq] at hit
    rcases mem_union.mp hit with old | new
    · exact (mem_union.mp old).resolve_left (fun h => disjoint_left.mp pools.left (sub h) mem)
    · exact (disjoint_left.mp pools.separate mem (rs new)).elim
  have lb : B ∩ N.used ⊆ R := by
    intro b hb
    obtain ⟨mem,hit⟩ := mem_inter.mp hb
    rw [eq] at hit
    apply (mem_union.mp hit).resolve_left
    intro old
    rcases mem_union.mp old with old | new
    · exact disjoint_left.mp pools.right (sub old) mem
    · exact disjoint_left.mp pools.separate (ls new) mem
  have ca := card_sdiff_add_card_inter A N.used
  have cb := card_sdiff_add_card_inter B N.used
  have ha := card_le_card la
  have hb := card_le_card lb
  omega

omit [DecidableEq G] [AddCommGroup G] in
theorem Pools.restrict (pools : Pools M x A B) {N : Matching I G} :
    Pools N x (A \ N.used) (B \ N.used) :=
  ⟨pools.separate.mono sdiff_subset sdiff_subset,
    disjoint_left.mpr (fun _ h e => (mem_sdiff.mp e).2 h),
    disjoint_left.mpr (fun _ h e => (mem_sdiff.mp e).2 h),
    pools.labelsA.mono sdiff_subset,pools.labelsB.mono sdiff_subset⟩

omit [AddCommGroup G] in
theorem choose_indices [Nonempty I] {W : Finset J} {g : J → G}
    (mem : ∀ p ∈ W, g p ∈ A.image x) (inj : Set.InjOn g ↑W) :
    ∃ i : J → I, W.image i ⊆ A ∧ Set.InjOn i ↑W ∧ ∀ p ∈ W, x (i p) = g p := by
  classical
  have one (p : J) : ∃ b, p ∈ W → b ∈ A ∧ x b = g p := by
    by_cases h : p ∈ W
    · obtain ⟨b,hb,e⟩ := mem_image.mp (mem p h)
      exact ⟨b,fun _ => ⟨hb,e⟩⟩
    exact ⟨Classical.arbitrary I,fun he => (h he).elim⟩
  choose i choose using one
  refine ⟨i,image_subset_iff.mpr (fun p hp => (choose p hp).1),?_,fun p hp => (choose p hp).2⟩
  intro p hp q hq eq
  exact inj hp hq ((choose p hp).2.symm.trans ((congrArg x eq).trans (choose q hq).2))

variable [Fintype G] {S : State I G} {U : Finset G} {m : ℕ}

theorem free_transfer [Nonempty I] (ready : S.Ready x U m)
    (pools : Pools S.current x A B) {W : Finset (G × G)} (sub : W ⊆ S.release x (A.image x))
    (start : Set.InjOn Prod.fst (↑W : Set (G × G))) (labels : Set.InjOn Prod.snd (↑W : Set (G × G)))
    (ends : Set.InjOn (finish (G:=G)) ↑W) :
    ∃ N, Transfer S.current N x A B W.card 0 := by
  have hit (p : G × G) (hp : p ∈ W) := State.release_mem (sub hp)
  obtain ⟨i,left,inj,eq⟩ := choose_indices (fun p hp => (hit p hp).2.1) labels
  have layer : Layer S.current x W i Prod.fst finish := by
    refine ⟨fun p hp h => disjoint_left.mp pools.left h (left (mem_image_of_mem _ hp)),
      fun p hp => mem_holes.mp (ready.kept (hit p hp).1),?_,inj,start,ends⟩
    intro p hp
    rw [eq p hp]
    rfl
  obtain ⟨N,install⟩ := layer.apply ready.ok
  have count := install.vacant ready.ok (fun p hp => (hit p hp).2.2)
  exact ⟨N,install.valid,count,W.image i,left,∅,empty_subset _,card_image_iff.mpr inj,
    Nat.zero_le _,N,_,filter_subset _ _,install.valid,install.used,install.old,
    .nil _,(union_empty _).symm⟩

end ModularGame.Many
