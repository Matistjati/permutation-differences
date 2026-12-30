import ModularGame.Gain

/-!
# Realizing a batch in the original occurrence set

Unchanged labels keep their old occurrence indices. An explicit
reserve of unused occurrences pays for all new labels.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {J I G : Type*} [DecidableEq G] [AddCommGroup G]
  {D T : Finset G} {σ : Equiv.Perm G} {h : G} {W : Finset J}
  {w : J → Journey T σ} {t u y : J → G} {C : ℕ} {S : Finset I}
  {M : Matching I G} {x : I → G}

def Extends (M : Matching I G) (x : I → G) (σ : Equiv.Perm G) :=
  ∀ i ∈ M.used, σ (M.src i) = M.dest x i

omit [DecidableEq G] in
theorem extension (ok : M.Valid x) : ∃ σ, Extends M x σ := by
  obtain ⟨σ,eq⟩ := Equiv.Perm.exists_extending_pair
    (fun i : ↥M.used => M.src i.val) (fun i : ↥M.used => M.dest x i.val)
    (fun a b e => Subtype.ext (ok.left a.property b.property e))
    (fun a b e => Subtype.ext (ok.right a.property b.property e))
  exact ⟨σ,fun i hi => eq ⟨i,hi⟩⟩

theorem Extends.image (ext : Extends M x σ) :
    (M.used.image (M.dest x)).image σ.symm = M.used.image M.src := by
  rw [image_image]
  exact image_congr (fun i hi => (σ.symm_apply_eq.mpr (ext i hi).symm))

theorem Extends.old [Nonempty I] [DecidableEq J] (ext : Extends M x σ) (ok : M.Valid x)
    {K : Finset G} (sub : K ⊆ M.used.image (M.dest x)) :
    ∃ f : G ⊕ J → I, Set.InjOn f (↑(K.image (Sum.inl : G → G ⊕ J)) : Set (G ⊕ J)) ∧
      ∀ q ∈ K, f (.inl q) ∈ M.used ∧ x (f (.inl q)) = q - σ.symm q := by
  let f : G ⊕ J → I := Sum.elim (Function.invFunOn (M.dest x) ↑M.used)
    (fun _ => Classical.arbitrary I)
  have old (i : I) (hi : i ∈ M.used) : f (.inl (M.dest x i)) = i :=
    ok.right.leftInvOn_invFunOn hi
  refine ⟨f,?_,?_⟩
  · intro a ha b hb eq
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hq)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hv)
    rw [old i hi,old j hj] at eq
    rw [eq]
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hq)
    rw [old i hi,σ.symm_apply_eq.mpr (ext i hi).symm]
    exact ⟨hi,by unfold Matching.dest; abel⟩

variable [DecidableEq I] [Nonempty I]

def Progress (M Q : Matching I G) (x : I → G) (D : Finset G) (S : Finset I)
    (gain cost : ℕ) : Prop :=
  Q.Valid x ∧ Q.used.card = M.used.card + gain ∧
  (∀ i ∈ Q.used \ M.used, i ∈ S ∧ x i ∈ D) ∧ (Q.used \ M.used).card ≤ cost

omit [DecidableEq G] [AddCommGroup G] [Nonempty I] in
theorem combine [DecidableEq J] {L V : Finset J} {U S : Finset I} {g k : J → I}
    {z : J → G} (dis : Disjoint U S)
    (old : Set.InjOn g (↑L : Set J)) (new : Set.InjOn k (↑(V \ L) : Set J))
    (kept : ∀ j ∈ L, g j ∈ U ∧ x (g j) = z j)
    (added : ∀ j ∈ V \ L, k j ∈ S ∧ x (k j) = z j ∧ z j ∈ D) :
    ∃ f : J → I, Set.InjOn f (↑V : Set J) ∧ (∀ j ∈ V, x (f j) = z j) ∧
      (∀ i ∈ V.image f \ U, i ∈ S ∧ x i ∈ D) ∧
      (V.image f \ U).card ≤ (V \ L).card := by
  let f (j : J) := if j ∈ L then g j else k j
  have info (j : J) (hj : j ∈ V) :
      x (f j) = z j ∧
      (j ∈ L → f j ∈ U) ∧
      (j ∉ L → f j ∈ S ∧ x (f j) ∈ D) := by
    by_cases h : j ∈ L
    · simp [f,h,(kept _ h).1,(kept _ h).2]
    · obtain ⟨mem,eq,inD⟩ := added j (mem_sdiff.mpr ⟨hj,h⟩)
      simp [f,h,mem,eq,inD]
  have sub : V.image f \ U ⊆ (V \ L).image f := by
    intro i hi
    obtain ⟨mem,fresh⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hj,fun h => fresh ((info _ hj).2.1 h)⟩)
  refine ⟨f,?_,fun j hj => (info j hj).1,?_,(card_le_card sub).trans card_image_le⟩
  · intro a ha b hb eq
    by_cases i : a ∈ L <;> by_cases j : b ∈ L
    · exact old i j (by simpa [f,i,j] using eq)
    · exact (disjoint_left.mp dis ((info a ha).2.1 i)
        (eq.symm ▸ ((info b hb).2.2 j).1)).elim
    · exact (disjoint_left.mp dis ((info b hb).2.1 j)
        (eq ▸ ((info a ha).2.2 i).1)).elim
    · exact new (mem_sdiff.mpr ⟨ha,i⟩) (mem_sdiff.mpr ⟨hb,j⟩)
        (by simpa [f,i,j] using eq)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hi)
    obtain ⟨mem,fresh⟩ := mem_sdiff.mp hj
    exact (info j mem).2.2 fresh

theorem Family.actual [Fintype G] [DecidableEq J] (ok : M.Valid x) (ext : Extends M x σ)
    (family : Family (M.used.image (M.dest x)) D W w t u y h C)
    (dis : Disjoint M.used S)
    (room : ∀ d ∈ D, W.card * (4*C+1) ≤ (S.filter (fun i => x i = d)).card) :
    ∃ Q : Matching I G, Progress M Q x D S W.card (W.card * (4*C+1)) := by
  obtain ⟨N,z,K,valid,size,sub,keep,fresh,budget⟩ := family.gain
  obtain ⟨g,old,info⟩ := ext.old (J:=J) ok sub
  obtain ⟨k,new,hk⟩ := reserve_map (x:=x) (S:=S) fresh (fun d hd => budget.trans (room d hd))
  have kept (j : G ⊕ J) (hj : j ∈ K.image Sum.inl) : g j ∈ M.used ∧ x (g j) = z j := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    rw [(keep q hq).2]
    exact info q hq
  obtain ⟨f,inj,eq,mem,card⟩ := combine dis old new kept
    (fun j hj => ⟨(hk _ hj).1,(hk _ hj).2,fresh _ hj⟩)
  obtain ⟨Q,good,used,_⟩ := transfer valid inj eq
  refine ⟨Q,good,?_,?_,?_⟩
  · rw [used,card_image_iff.mpr inj,size,card_image_iff.mpr ok.right]
  · rw [used]
    exact mem
  · rw [used]
    exact card.trans budget

end ModularGame.Flow.Split
