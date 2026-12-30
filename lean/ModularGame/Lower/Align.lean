import ModularGame.Lower.Actions

/-!
# Partially coupled layouts

The clean names have physical hole locations with exactly the recorded
occupied runs and both endpoints unused as destinations. The relation
between a right and a left endpoint is equivalent to adjacency whenever
both names are clean.
-/
open Finset ModularGame.Matching Function
noncomputable section
namespace ModularGame.Lower.Binary

variable {A I : Type*} {n : ℕ}

def low (R : A → Gap) (J : A → ZMod n) (v : Bool) (i : A) :=
  ((R i).view v).left (bit n v) (dir n v) (J i)
def high (R : A → Gap) (J : A → ZMod n) (v : Bool) (i : A) :=
  ((R i).view v).right (bit n v) (dir n v) (J i)

structure Align (R : A → Gap) (J : A → ZMod n) (K : Finset A) (σ : Equiv.Perm A)
    (M : Matching I (ZMod n)) (x : I → ZMod n) (v : Bool) : Prop where
  inj : Set.InjOn J ↑K
  tile : ∀ i ∈ K, Tile M x (bit n v) (dir n v) (J i) ((R i).view v)
  adj : ∀ i ∈ K, ∀ j ∈ K, high R J v i = low R J v j ↔ face v σ i = j

variable {R : A → Gap} {J : A → ZMod n} {K S : Finset A} {σ : Equiv.Perm A}
    {M N : Matching I (ZMod n)} {x : I → ZMod n} {v : Bool}

theorem Align.turn (q : Align R J K σ M x v) : Align R J K σ M x (!v) := by
  refine ⟨q.inj,?_,?_⟩
  · intro i hi
    have e := (q.tile i hi).rev
    rw [switch,← Binary.turn] at e
    rw [Gap.view_flip]
    exact e
  · intro i hi j hj
    unfold high low
    have rev := q.adj j hj i hi
    unfold high low at rev
    rw [Gap.view_flip,Gap.view_flip,← switch, Binary.turn,Gap.right_rev,Gap.left_rev,
      eq_comm,rev]
    have h : face (!v) σ = (face v σ)⁻¹ := by cases v <;> simp [face]
    rw [h]
    exact ((face v σ).symm_apply_eq.trans eq_comm).symm

theorem Align.view (q : Align R J K σ M x v) (u : Bool) : Align R J K σ M x u := by
  have h : u=v ∨ u=(!v) := by cases u <;> cases v <;> simp
  rcases h with rfl|rfl
  · exact q
  · exact q.turn

theorem Align.low_inj (q : Align R J K σ M x v) : Set.InjOn (low R J v) ↑K :=
  fun i hi j hj e => q.inj hi hj ((q.tile i hi).left_unique (q.tile j hj) e)
theorem Align.high_inj (q : Align R J K σ M x v) : Set.InjOn (high R J v) ↑K :=
  fun i hi j hj e => q.inj hi hj ((q.tile i hi).right_unique (q.tile j hj) e)

theorem Align.agree {F : A → ZMod n} (q : Align R J K σ M x v) (same : ∀ i ∈ K, F i=J i) :
    Align R F K σ M x v := by
  refine ⟨fun i hi j hj e => q.inj hi hj ((same i hi).symm.trans (e.trans (same j hj))),?_,?_⟩
  · intro i hi
    rw [same i hi]
    exact q.tile i hi
  · intro i hi j hj
    unfold high low
    rw [same i hi,same j hj]
    exact q.adj i hi j hj

variable [DecidableEq A] [NeZero n]

/-- Every clean name can be kept fixed when the two sets of holes are
put into bijection. -/
theorem Align.assign (q : Align R J K σ M x v) (sub : K ⊆ S) (count : S.card = M.holes.card) :
    ∃ F : A → ZMod n, Align R F K σ M x v ∧ Set.BijOn F ↑S ↑M.holes := by
  let D := S \ K
  let E := M.holes \ K.image J
  have hi' : K.image J ⊆ M.holes := by
    intro z hz
    obtain ⟨i,h,rfl⟩ := mem_image.mp hz
    exact mem_holes.mpr (q.tile i h).hole
  have eq : Fintype.card D = Fintype.card E := by
    simp only [D,E,Fintype.card_coe,card_sdiff_of_subset sub,card_sdiff_of_subset hi',
      card_image_of_injOn q.inj,count]
  let e := Fintype.equivOfCardEq eq
  let F (i : A) := if h : i ∈ D then (e ⟨i,h⟩).val else J i
  have same (i : A) (h : i ∈ K) : F i=J i :=
    dite_eq_right (fun g => (mem_sdiff.mp g).2 h)
  have old (i : A) (h : i ∈ K) : F i ∈ K.image J :=
    mem_image.mpr ⟨i,h,(same _ h).symm⟩
  have oth (i : A) (h : i ∈ D) : F i ∈ M.holes ∧ F i ∉ K.image J := by
    unfold F
    rw [dite_eq_left h]
    exact mem_sdiff.mp (e ⟨i,h⟩).property
  have maps : Set.MapsTo F ↑S ↑M.holes := by
    intro i hi
    by_cases h : i ∈ K
    · exact hi' (old i h)
    · exact (oth i (mem_sdiff.mpr ⟨hi,h⟩)).1
  have inj : Set.InjOn F ↑S := by
    intro i hi j hj g
    by_cases a : i ∈ K <;> by_cases b : j ∈ K
    · exact q.inj a b ((same i a).symm.trans (g.trans (same j b)))
    · exact ((oth j (mem_sdiff.mpr ⟨hj,b⟩)).2 (g ▸ old i a)).elim
    · exact ((oth i (mem_sdiff.mpr ⟨hi,a⟩)).2 (g.symm ▸ old j b)).elim
    · have h₁ : i ∈ D := mem_sdiff.mpr ⟨hi,a⟩
      have h₂ : j ∈ D := mem_sdiff.mpr ⟨hj,b⟩
      unfold F at g
      rw [dite_eq_left h₁,dite_eq_left h₂] at g
      exact congrArg Subtype.val (e.injective (Subtype.ext g))
  have onto : S.image F = M.holes := eq_of_subset_of_card_le
    (by intro z hz; obtain ⟨i,h,rfl⟩ := mem_image.mp hz; exact maps h)
    (by rw [card_image_of_injOn inj,count])
  refine ⟨F,q.agree same,maps,inj,?_⟩
  intro z hz
  obtain ⟨i,h,g⟩ := mem_image.mp (show z ∈ S.image F by rwa [onto])
  exact ⟨i,h,g⟩


omit [NeZero n] [DecidableEq A] in
theorem neighbor_eq {d i : A} : i = neighbor v d σ ↔ face v σ i = d :=
  (face v σ).eq_symm_apply

omit [NeZero n] in
theorem cut_edge {d i : A} (ne : i ≠ d) :
    face v (cut v d σ) i = face v σ (if i=neighbor v d σ then d else i) := by
  rw [cut,face_twice,Equiv.Perm.mul_apply]
  split
  next e => rw [e,Equiv.swap_apply_right]
  next h => rw [Equiv.swap_apply_of_ne_of_ne ne h]

omit [NeZero n] [DecidableEq A] in
theorem pair_average {T : Finset (ZMod n)} {f : A → ZMod n} (bij : Set.BijOn f ↑S ↑T)
    (C : ZMod n × ZMod n → ℝ) :
    Finset.expect S.offDiag (fun p => C (pairAt f p)) = Finset.expect T.offDiag C := by
  refine expect_bij (fun p _ => pairAt f p) ?_ (fun _ _ => rfl) ?_ ?_
  · intro p hp
    obtain ⟨a,b,c⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨bij.1 a,bij.1 b,fun e => c (bij.2.1 a b e)⟩
  · intro p hp q hq e
    obtain ⟨a,b,_⟩ := mem_offDiag.mp hp
    obtain ⟨c,d,_⟩ := mem_offDiag.mp hq
    exact Prod.ext (bij.2.1 a c (Prod.mk.inj e).1) (bij.2.1 b d (Prod.mk.inj e).2)
  · intro p hp
    obtain ⟨a,b,c⟩ := mem_offDiag.mp hp
    obtain ⟨i,hi,fi⟩ := bij.2.2 a
    obtain ⟨j,hj,fj⟩ := bij.2.2 b
    have ne : i ≠ j := fun e => c (fi.symm.trans ((congrArg f e).trans fj))
    exact ⟨(i,j),mem_offDiag.mpr ⟨hi,hj,ne⟩,Prod.ext fi fj⟩

end ModularGame.Lower.Binary
