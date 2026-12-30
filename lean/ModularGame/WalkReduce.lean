import ModularGame.WalkPrefix
import ModularGame.LoopErasure
import ModularGame.Actual

/-!
# Loop-erased walks as proposals using fresh occurrences

Only occupied destinations are used as intermediate steps. Each
visit to an old source comes with an actual input occurrence from
the packet, and the final occurrence is retained for closing.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Virtual Matching Flow.Split

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {M : Matching I G} {x : I → G} {X : Finset I} {σ : Equiv.Perm G}
  {h t : G} {j : ℕ}

def values (x : I → G) (X : Finset I) (a : ↥X) := x a.val

theorem reduce (ext : Extends M x σ) {e : Packet (↥X) j}
    (alive : Alive (M.vacant x) σ (values x X) t e) :
    ∃ L f, Reduced M x t (position σ (values x X) t e (Fin.last j)) L f ∧
      L.length ≤ j ∧ ∀ a ∈ L,
        (∃ i : Fin j, (e i.castSucc).val = f a) ∧
        ∃ i, position σ (values x X) t e i = M.src a := by
  induction j with
  | zero => exact ⟨[],id,reduced_nil _ _ _,by simp,by simp⟩
  | succ j ih =>
    let e' : Packet (↥X) j := Fin.init e
    let x' := values x X
    let v := position σ x' t e' (Fin.last j)
    obtain ⟨L,f,p,short,uses⟩ := ih alive.init
    have mem : endpoint σ x' t j e' ∈ M.used.image (M.dest x) :=
      not_not.mp fun out => alive.last (mem_compl.mpr out)
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    have last : position σ x' t e (Fin.last (j+1)) = M.src i := by
      rw [position_last]
      exact σ.symm_apply_eq.mpr (eq.symm.trans (ext i hi).symm)
    have step : v + x (e' (Fin.last j)).val = M.dest x i :=
      (finish σ x' t e').trans eq.symm
    have fresh (k : I) (hk : k ∈ L) : f k ≠ (e' (Fin.last j)).val := by
      obtain ⟨a,ha⟩ := (uses k hk).1
      exact fun he => alive.init.fresh a (Subtype.ext (ha.trans he))
    obtain ⟨K,g,q,small,subset⟩ := p.extend hi step fresh
    refine ⟨K,g,by rw [last]; exact q,small.trans (Nat.succ_le_succ short),?_⟩
    intro k hk
    rcases subset k hk with ⟨rfl,new⟩ | ⟨old,keep⟩
    · exact ⟨⟨Fin.last j,new.symm⟩,⟨_,last⟩⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := uses k old
    exact ⟨⟨a.castSucc,ha.trans keep.symm⟩,⟨b.castSucc,by rw [position_init]; exact hb⟩⟩

theorem proposal (ext : Extends M x σ) (start : t ∈ M.starts x h)
    {e : Packet (↥X) j} (alive : Alive (M.vacant x) σ (values x X) t e) :
    ∃ o : Offer I G, o.Valid M x h X (endpoint σ (values x X) t j e) ∧
      o.steps.length ≤ j ∧
      (∀ a ∈ o.labels, ∃ l, (e l).val = a) ∧
      (∀ v ∈ o.sites M, ∃ l, position σ (values x X) t e l = v) ∧
      o.start = t ∧ o.last = position σ (values x X) t e (Fin.last j) ∧
      o.final = (e (Fin.last j)).val := by
  obtain ⟨L,f,p,short,used⟩ := reduce ext alive
  let o : Offer I G := ⟨t,L,position σ (values x X) t e (Fin.last j),
    (e (Fin.last j)).val,f⟩
  have lab (a : I) (ha : a ∈ o.labels) : ∃ l, (e l).val = a := by
    rcases mem_insert.mp ha with final | sub
    · exact ⟨Fin.last j,final.symm⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp sub
    obtain ⟨i,hi⟩ := (used k (List.mem_toFinset.mp hk)).1
    exact ⟨i.castSucc,hi⟩
  refine ⟨o,⟨p.walk,start,?_,p.simple,?_,p.inj,?_,finish _ _ _ _⟩,short,lab,?_,rfl,rfl,rfl⟩
  · intro hit
    obtain ⟨i,hi,eq⟩ := mem_image.mp hit
    exact p.clear i (List.mem_toFinset.mp hi) eq
  · intro a ha
    obtain ⟨i,rfl⟩ := lab a ha
    exact (e i).property
  · intro hit
    obtain ⟨k,hk,eq⟩ := mem_image.mp hit
    obtain ⟨i,hi⟩ := (used k (List.mem_toFinset.mp hk)).1
    exact alive.fresh i (Subtype.ext (hi.trans eq))
  · intro v hv
    rcases mem_insert.mp hv with first | sub
    · exact ⟨0,first.symm⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp sub
    exact (used k (List.mem_toFinset.mp hk)).2

end ModularGame.Samples
