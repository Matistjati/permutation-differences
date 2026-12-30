import ModularGame.Correction

/-!
# Restoring input occurrence indices and completing the matching

An occurrence is assigned the index of the same rank within its label
in the original list. The corresponding source and destination remain
unchanged. Single insertions take care of the remaining holes, with
the sum condition forcing the last assignment.
-/
open Finset
noncomputable section
namespace ModularGame.Retire
open Few Levels Matching

variable {G I J : Type*} [DecidableEq G] [Fintype I] [Fintype J]
  {x : I → G} {y : J → G} {U : Finset I} {V : Finset J}

def number (x : I → G) (U : Finset I) (i : I) :=
  position (U.filter (fun j => x j = x i)) (Fintype.equivFin I) i

omit [Fintype J] in
theorem number_lt {i : I} (x : I → G) (hi : i ∈ U) :
    number x U i < amount x U (x i) :=
  position_lt (S:=U.filter (fun j => x j = x i)) (i:=i) (mem_filter.mpr ⟨hi,rfl⟩) _

omit [Fintype J] in
theorem has_number {d : G} {k : ℕ} (h : k < amount x U d) :
    ∃ i ∈ U, x i = d ∧ number x U i = k := by
  let T := U.filter (fun j => x j = d)
  have hk : k ∈ range T.card := mem_range.mpr h
  rw [← position_range T (Fintype.equivFin I).injective] at hk
  obtain ⟨i,hi,eq⟩ := mem_image.mp hk
  obtain ⟨mem,same⟩ := mem_filter.mp hi
  exact ⟨i,mem,same,by unfold number; rw [same]; exact eq⟩

omit [Fintype J] in
theorem number_inj {i j : I} (hi : i ∈ U) (hj : j ∈ U) (eq : x i = x j)
    (same : number x U i = number x U j) : i = j := by
  unfold number at same
  rw [eq] at same
  exact position_inj (U.filter (fun a => x a = x j)) (Fintype.equivFin I).injective
    (mem_filter.mpr ⟨hi,eq⟩) (mem_filter.mpr ⟨hj,rfl⟩) same

theorem assign [Nonempty I] (le : ∀ d, amount y V d ≤ amount x U d) :
    ∃ f : J → I, Set.InjOn f (↑V : Set J) ∧ ∀ j ∈ V, f j ∈ U ∧ x (f j) = y j := by
  have one (j : J) : ∃ i, j ∈ V →
      i ∈ U ∧ x i = y j ∧ number x U i = number y V j := by
    by_cases hj : j ∈ V
    · obtain ⟨i,hi,eq,num⟩ := has_number ((number_lt y hj).trans_le (le _))
      exact ⟨i,fun _ => ⟨hi,eq,num⟩⟩
    · exact ⟨Classical.arbitrary I,fun h => (hj h).elim⟩
  choose f hf using one
  refine ⟨f,?_,fun j hj => ⟨(hf j hj).1,(hf j hj).2.1⟩⟩
  intro i hi j hj eq
  obtain ⟨_,ei,ni⟩ := hf i hi
  obtain ⟨_,ej,nj⟩ := hf j hj
  rw [eq] at ei ni
  exact number_inj hi hj (ei.symm.trans ej) (ni.symm.trans nj)

variable [AddCommGroup G] [DecidableEq I] {M : Matching J G} {Q : Matching I G}

def Relabel (M : Matching J G) (y : J → G) (Q : Matching I G) (x : I → G) :=
  ∃ f : J → I, Set.InjOn f (↑M.used : Set J) ∧ Q.used = M.used.image f ∧
    ∀ j ∈ M.used, x (f j) = y j ∧ Q.src (f j) = M.src j

theorem relabel [Nonempty I] [Nonempty J] (ok : M.Valid y)
    (le : ∀ d, amount y M.used d ≤ amount x univ d) :
    ∃ Q, Relabel M y Q x ∧ Q.Valid x ∧ Q.used.card = M.used.card := by
  obtain ⟨f,inj,hit⟩ := assign le
  let Q : Matching I G := ⟨M.used.image f,fun i =>
    M.src (Function.invFunOn f (↑M.used : Set J) i)⟩
  have a (j : J) (hj : j ∈ M.used) : Q.src (f j) = M.src j :=
    congrArg M.src (inj.leftInvOn_invFunOn hj)
  have b (j : J) (hj : j ∈ M.used) : Q.dest x (f j) = M.dest y j := by
    rw [dest,a j hj,(hit _ hj).2]
    rfl
  refine ⟨Q,⟨f,inj,rfl,fun j hj => ⟨(hit _ hj).2,a j hj⟩⟩,⟨?_,?_⟩,card_image_iff.mpr inj⟩
  · intro i hi k hk eq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
    rw [a j hj,a t ht] at eq
    exact congrArg f (ok.left hj ht eq)
  · intro i hi k hk eq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
    rw [b j hj,b t ht] at eq
    exact congrArg f (ok.right hj ht eq)

variable [Fintype G]

def Completion (M : Matching J G) (y : J → G) (x : I → G)
    (a b : I ≃ G) (c : ℕ) :=
  (∀ i, x i = a i + b i) ∧
  ∃ Q P, Relabel M y Q x ∧ Q.Valid x ∧ Exec x Q P c ∧ P.pending.card = 1 ∧
    ∀ i ∈ P.used, a i = P.dest x i ∧ b i = -P.src i

theorem complete [Nonempty J] (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (ok : M.Valid y) (pos : 0 < M.holes.card)
    (le : ∀ d, amount y M.used d ≤ amount x univ d) :
    ∃ a b c, Completion M y x a b c ∧ c ≤ M.holes.card * Fintype.card G := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact Fintype.card_pos)
  obtain ⟨Q,initial,valid,count⟩ := relabel ok le
  have eq : Q.pending.card = M.holes.card := by rw [pending,card_compl,size,count,ok.card_holes]
  obtain ⟨P,c,exec,last,cost⟩ := tail_run valid size (by rwa [eq])
  obtain ⟨i,hi⟩ := card_eq_one.mp last
  obtain ⟨p,q,diff,keep⟩ := (exec.valid valid).finish size hi zero
  refine ⟨q,p.trans (Equiv.neg G),c,⟨?_,Q,P,initial,valid,exec,last,?_⟩,by rwa [← eq]⟩
  · intro j
    change x j = q j + -p j
    rw [← sub_eq_add_neg,diff]
  · intro j hj
    exact ⟨(keep _ hj).2,congrArg Neg.neg (keep _ hj).1⟩

end ModularGame.Retire
