import ModularGame.Template.Local
import ModularGame.Vacancy

/-!
# Installing a family of changes with one reflection

Index old slots by their sources u. Slot u retains its destination
σ u and requests a new source p u. Postpone all requests on
reflection starts. Open them simultaneously and restore their
edges. This proof works with arbitrary free intermediate vertices.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G J : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M N : State G} {Q : Matching J G} {x : J → G}

structure Represents (Q : Matching J G) (x : J → G) (N : State G) : Prop where
  valid : Q.Valid x
  occupied : N.S = Q.used.image Q.src
  extendsMap : Flow.Split.Extends Q x N.σ

omit [Fintype G] in
theorem represent (ok : Q.Valid x) : ∃ N, Represents Q x N := by
  obtain ⟨σ,ext⟩ := Flow.Split.extension ok
  exact ⟨⟨Q.used.image Q.src,σ⟩,ok,rfl,ext⟩

omit [Fintype G] in
theorem Represents.size (q : Represents Q x N) : N.S.card = Q.used.card := by
  rw [q.occupied,card_image_of_injOn q.valid.left]

omit [Fintype G] in
theorem Represents.count (q : Represents Q x N) (d : G) : N.count d = freq Q.used x d := by
  rw [State.count,q.occupied,freq,card_filter,sum_image q.valid.left,freq,card_filter]
  apply sum_congr rfl
  intro i hi
  rw [State.label,q.extendsMap i hi,Matching.dest,add_sub_cancel_left]

theorem Represents.vacant (q : Represents Q x N) : unused N = Q.vacant x := by
  rw [unused,Matching.vacant,q.occupied,image_image]
  exact congrArg (fun S : Finset G => Sᶜ) (image_congr q.extendsMap)

variable {T : Finset G} {h : G} {p : G → G}

structure Requests (M : State G) (T : Finset G) (h : G) (p : G → G) : Prop where
  inside : T ⊆ M.S
  fixed : ∀ i ∈ M.S \ T, p i = i
  inj : Set.InjOn p ↑T
  safe : ∀ i ∈ T, p i ∈ M.S → p i ∈ T ∨ h-p i ∈ unused M

def labels (M : State G) (p : G → G) (i : G) := M.σ i - p i

def late (M : State G) (T : Finset G) (h : G) (p : G → G) :=
  T.filter (fun i => h-p i ∈ unused M)

def restrict (M : State G) (T : Finset G) (h : G) (p : G → G) : Matching G G :=
  ⟨M.S \ late M T h p,p⟩

def restore (M : State G) (T : Finset G) (h : G) (p : G → G)
    (Q : Matching G G) : Matching G G :=
  ⟨M.S,fun i => if i ∈ late M T h p then p i else Q.src i⟩

abbrev Opening (M : State G) (T : Finset G) (h : G) (p : G → G)
    (Q : Matching G G) (c : ℕ) :=
  Matching.Opened (restrict M T h p) Q (labels M p) h
    ((late M T h p).image p) (fun _ => False) c

theorem cut_dest (M : State G) (T : Finset G) (h : G) (p : G → G) (i : G) :
    (restrict M T h p).dest (labels M p) i = M.σ i := add_sub_cancel _ _

theorem Requests.valid (a : Requests M T h p) :
    (restrict M T h p).Valid (labels M p) := by
  have far (i : G) (hi : i ∈ M.S \ late M T h p) (hit : i ∈ T) :
      p i ∉ M.S \ T := by
    intro bad
    obtain ⟨old,out⟩ := mem_sdiff.mp bad
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hit,(a.safe i hit old).resolve_left out⟩)
  constructor
  · intro i hi j hj eq
    change p i = p j at eq
    have old := (mem_sdiff.mp hi).1
    have old' := (mem_sdiff.mp hj).1
    by_cases pi : i ∈ T <;> by_cases pj : j ∈ T
    · exact a.inj pi pj eq
    · have stay := mem_sdiff.mpr ⟨old',pj⟩
      exact (far i hi pi ((eq.trans (a.fixed j stay)).symm ▸ stay)).elim
    · have stay := mem_sdiff.mpr ⟨old,pi⟩
      exact (far j hj pj ((eq.symm.trans (a.fixed i stay)).symm ▸ stay)).elim
    rwa [a.fixed i (mem_sdiff.mpr ⟨old,pi⟩),a.fixed j (mem_sdiff.mpr ⟨old',pj⟩)] at eq
  · intro i _ j _ eq
    rw [cut_dest,cut_dest] at eq
    exact M.σ.injective eq

theorem Requests.opened (a : Requests M T h p) :
    ∃ Q c, Opening M T h p Q c := by
  apply Matching.open_starts a.valid (fun _ _ => Iff.rfl) _ (fun _ _ => id)
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  apply Matching.mem_starts.mpr
  intro j hj eq
  rw [Matching.head,cut_dest] at eq
  apply mem_compl.mp (mem_filter.mp hi).2
  exact mem_image.mpr ⟨j,(mem_sdiff.mp hj).1,by rw [← eq,sub_sub_cancel]⟩

theorem Requests.restored (a : Requests M T h p) {Q : Matching G G} {c : ℕ}
    (b : Opening M T h p Q c) :
    (restore M T h p Q).Valid (labels M p) := by
  let L := late M T h p
  let y := labels M p
  let Z := restore M T h p Q
  have ok := b.run.valid a.valid
  have old (i : G) (hi : i ∈ M.S) (out : i ∉ L) : i ∈ Q.used := by
    rw [b.run.used]
    exact mem_sdiff.mpr ⟨hi,out⟩
  have stays (i : G) (out : i ∉ L) : Z.src i = Q.src i ∧ Z.dest y i = Q.dest y i := by
    simp [Z,restore,Matching.dest,show i ∉ late M T h p from out]
  have put (i : G) (hi : i ∈ L) : Z.src i = p i ∧ Z.dest y i = M.σ i := by
    simp [Z,restore,Matching.dest,y,labels,show i ∈ late M T h p from hi]
  have apart (i : G) (hi : i ∈ L) (j : G) (hj : j ∈ Q.used) : Q.dest y j ≠ M.σ i := by
    have start : h-M.σ i ∈ (restrict M T h p).starts y h := by
      apply Matching.mem_starts.mpr
      intro k hk eq
      rw [Matching.head,cut_dest] at eq
      exact (mem_sdiff.mp hk).2 ((M.σ.injective (sub_right_inj.mp eq)).symm ▸ hi)
    have out : h-M.σ i ∉ L.image p := by
      intro hit
      obtain ⟨k,hk,eq⟩ := mem_image.mp hit
      have m := (mem_filter.mp hk).2
      rw [eq,sub_sub_cancel] at m
      exact mem_compl.mp m (mem_image_of_mem _ (a.inside (mem_filter.mp hi).1))
    intro eq
    exact Matching.mem_starts.mp (b.clear _ start out) _ hj
      (congrArg (fun z => h-z) eq)
  constructor
  · intro i hi j hj eq
    change Z.src i = Z.src j at eq
    by_cases pi : i ∈ L <;> by_cases pj : j ∈ L
    · rw [(put i pi).1,(put j pj).1] at eq
      exact a.inj (mem_filter.mp pi).1 (mem_filter.mp pj).1 eq
    · rw [(put i pi).1,(stays j pj).1] at eq
      exact (b.free _ (mem_image_of_mem _ pi) _ (old j hj pj) eq.symm).elim
    · rw [(stays i pi).1,(put j pj).1] at eq
      exact (b.free _ (mem_image_of_mem _ pj) _ (old i hi pi) eq).elim
    rw [(stays i pi).1,(stays j pj).1] at eq
    exact ok.left (old i hi pi) (old j hj pj) eq
  · intro i hi j hj eq
    change Z.dest y i = Z.dest y j at eq
    by_cases pi : i ∈ L <;> by_cases pj : j ∈ L
    · rw [(put i pi).2,(put j pj).2] at eq
      exact M.σ.injective eq
    · rw [(put i pi).2,(stays j pj).2] at eq
      exact (apart i pi j (old j hj pj) eq.symm).elim
    · rw [(stays i pi).2,(put j pj).2] at eq
      exact (apart j pj i (old i hi pi) eq).elim
    rw [(stays i pi).2,(stays j pj).2] at eq
    exact ok.right (old i hi pi) (old j hj pj) eq

structure Installed (M N : State G) (T : Finset G) (h : G) (p : G → G) (c : ℕ) : Prop where
  req : Requests M T h p
  trace : ∃ Q, Opening M T h p Q c ∧ Represents (restore M T h p Q) (labels M p) N
  cost : c ≤ M.S.card
  size : N.S.card = M.S.card
  count : ∀ d, N.count d + freq T M.label d = M.count d + freq T (labels M p) d

theorem install (a : Requests M T h p) : ∃ N c, Installed M N T h p c := by
  obtain ⟨Q,c,op⟩ := a.opened
  obtain ⟨N,rep⟩ := represent (a.restored op)
  refine ⟨N,c,a,⟨Q,op,rep⟩,op.work.trans (card_le_card sdiff_subset),rep.size,?_⟩
  intro d
  rw [rep.count]
  have eq : freq (M.S \ T) (labels M p) d = freq (M.S \ T) M.label d :=
    congrArg Finset.card (filter_congr fun i hi => by rw [labels,a.fixed _ hi,State.label])
  change freq M.S (labels M p) d + _ = freq M.S M.label d + _
  rw [← degree_diff a.inside (labels M p),← degree_diff a.inside M.label,eq]
  omega

end ModularGame.Template
