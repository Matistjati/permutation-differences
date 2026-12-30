import ModularGame.InitialReserve

/-!
# Exchanging a prescribed occurrence for an eligible old occurrence

Remove the old occurrence i. The start associated with its destination
and the incoming label still exists. Its path may have been shortened
by the removal. Reversing this path frees the desired source, and the
removed destination remains unused.
-/
open Finset
noncomputable section
namespace ModularGame.Trade
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq I]
  {M N : Matching I G} {x : I → G} {i j : I} {s t h r v : G}

def erase (M : Matching I G) (i : I) : Matching I G := ⟨M.used.erase i,M.src⟩

def put (M : Matching I G) (j : I) (t : G) : Matching I G :=
  ⟨insert j M.used,Function.update M.src j t⟩

theorem erase_valid (ok : M.Valid x) (i : I) : (erase M i).Valid x :=
  ⟨ok.left.mono (erase_subset _ _),ok.right.mono (erase_subset _ _)⟩

theorem put_valid (ok : M.Valid x) (fresh : j ∉ M.used) (free : M.Free t)
    (openDest : ∀ i ∈ M.used, M.dest x i ≠ t+x j) : (put M j t).Valid x := by
  have on (a : I) (ha : a ∈ M.used) : (put M j t).src a = M.src a := by
    have ne : a ≠ j := fun e => fresh (e ▸ ha)
    exact Function.update_of_ne ne _ _
  have right (a : I) (ha : a ∈ M.used) : (put M j t).dest x a = M.dest x a := by
    rw [dest,on a ha]
    rfl
  have root : (put M j t).src j = t := Function.update_self _ _ _
  have target : (put M j t).dest x j = t+x j := by rw [dest,root]
  constructor
  · intro a hA b hB eq
    rcases mem_insert.mp hA with rfl | ha <;> rcases mem_insert.mp hB with rfl | hb
    · rfl
    · rw [root,on _ hb] at eq
      exact (free _ hb eq.symm).elim
    · rw [root,on _ ha] at eq
      exact (free _ ha eq).elim
    · rw [on _ ha,on _ hb] at eq
      exact ok.left ha hb eq
  · intro a hA b hB eq
    rcases mem_insert.mp hA with rfl | ha <;> rcases mem_insert.mp hB with rfl | hb
    · rfl
    · rw [target,right _ hb] at eq
      exact (openDest _ hb eq.symm).elim
    · rw [target,right _ ha] at eq
      exact (openDest _ ha eq).elim
    · rw [right _ ha,right _ hb] at eq
      exact ok.right ha hb eq

theorem erase_reaches (ok : M.Valid x) (hs : M.Free s)
    (walk : (erase M i).Reaches x h r v) :
    M.Reaches x h s v ↔ M.Reaches x h s r := by
  obtain ⟨k,path⟩ := walk
  induction path with
  | stop => rfl
  | @step a ha _ _ ih => exact (reaches_iff ok hs (mem_erase.mp ha).2).trans ih

theorem shorter (ok : M.Valid x) (hs : M.Free s) (old : M.Reaches x h s t)
    (next : (erase M i).Reaches x h r t) :
    (erase M i).path x h r ⊆ M.path x h s := by
  have endAt := (erase_reaches ok hs next).mp old
  intro a ha
  obtain ⟨mem,reach⟩ := mem_path.mp ha
  exact mem_path.mpr ⟨(mem_erase.mp mem).2,(erase_reaches ok hs reach).mpr endAt⟩

variable [Fintype G] [DecidableEq G]

omit [DecidableEq I] in
theorem start_end (ok : M.Valid x) (start : t ∈ M.starts x h) :
    ∃ r, M.Free r ∧ ∃ P, M.Trace x h r P t := by
  obtain ⟨f,pair⟩ := pairing_exists ok h
  rw [← pair.image ok] at start
  obtain ⟨r,hr,rfl⟩ := mem_image.mp start
  exact ⟨r,mem_holes.mp hr,pair r hr⟩

omit [DecidableEq I] in
theorem same_start (ok : M.Valid x) (hs : M.Free s)
    (ht : t ∈ M.starts x h) (hv : v ∈ M.starts x h)
    (a : M.Reaches x h s t) (b : M.Reaches x h s v) : t = v := by
  obtain ⟨r,hr,_,pt⟩ := start_end ok ht
  obtain ⟨u,hu,_,pv⟩ := start_end ok hv
  have e := a.unique ok hs hr ⟨_,pt.depth .stop⟩
  have f := b.unique ok hs hu ⟨_,pv.depth .stop⟩
  subst r u
  exact (pt.unique ok pv).2.symm

omit [DecidableEq I] in
theorem start_kept (ok : M.Valid x) (hs : M.Free s)
    (ht : t ∈ M.starts x h) (hv : v ∈ M.starts x h)
    (a : M.Reaches x h s t) (ne : t ≠ v) :
    v ∈ (M.flip x h s).starts x h := by
  apply mem_starts.mpr
  intro i hi eq
  by_cases hit : M.Reaches x h s (M.src i)
  · rw [(flip_of_hit hit).2] at eq
    exact ne (same_start ok hs ht hv a (eq ▸ hit))
  · rw [(flip_of_miss hit).2] at eq
    exact mem_starts.mp hv i hi eq

def source (M : Matching I G) (x : I → G) (i j : I) := M.dest x i - x j

def Exchange (M N : Matching I G) (x : I → G) (i j : I) (h : G) (c : ℕ) :=
  let D := erase M i
  ∃ r P, D.Free r ∧ D.Trace x h r P (source M x i j) ∧ c = P.length ∧
    N = put (D.flip x h r) j (source M x i j)

theorem exchange (ok : M.Valid x) (hi : i ∈ M.used) (hj : j ∉ M.used) (hs : M.Free s)
    (start : source M x i j ∈ M.starts x h)
    (old : M.Reaches x h s (source M x i j)) :
    ∃ N c, Exchange M N x i j h c ∧ N.Valid x ∧ N.used = insert j (M.used.erase i) ∧
      c ≤ (M.path x h s).card := by
  let D := erase M i
  let t := source M x i j
  have valid : D.Valid x := erase_valid ok i
  have ht : t ∈ D.starts x h :=
    mem_starts.mpr fun a ha => mem_starts.mp start _ (mem_erase.mp ha).2
  have hv : M.head x h i ∈ D.starts x h := by
    apply mem_starts.mpr
    intro a ha eq
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    exact ne (ok.head_inj h mem hi eq)
  have ne : t ≠ M.head x h i := (mem_starts.mp start i hi).symm
  obtain ⟨r,hr,P,trace⟩ := start_end valid ht
  have reach : D.Reaches x h r t := ⟨_,trace.depth .stop⟩
  have keep := start_kept valid hr ht hv reach ne
  have clear (a : I) (ha : a ∈ (D.flip x h r).used) :
      (D.flip x h r).dest x a ≠ t+x j := by
    intro eq
    apply mem_starts.mp keep a ha
    rw [head,eq,show t + x j = M.dest x i from sub_add_cancel _ _]
    rfl
  have fresh : j ∉ (D.flip x h r).used := fun bad => hj (mem_erase.mp bad).2
  have update := put_valid (flip_valid valid hr) fresh trace.return_flip clear
  refine ⟨_,P.length,⟨r,P,hr,trace,rfl,rfl⟩,update,rfl,?_⟩
  rw [trace.length_eq valid hr]
  exact card_le_card (shorter ok hs old reach)

end ModularGame.Trade
