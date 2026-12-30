import ModularGame.OwnerCross

/-!
# Collecting new holes while preserving partners

The state stores the current matching, collected holes, the original
records at those holes and the cumulative number of reversed edges.
Any event in the declared finite set gives a legal next state.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching Mixing

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {M : Matching I G} {x : I → G} {U X Y : Finset G}
  {p : G × G} {m k : ℕ}

open scoped Classical in
def pairing (M : Matching I G) (x : I → G) (h : G) : G → G :=
  if ok : M.Valid x then (pairing_exists ok h).choose else id

theorem pair_ok (ok : M.Valid x) (h : G) : M.Pairing x h (pairing M x h) := by
  rw [pairing,dite_eq_left ok]
  exact (pairing_exists ok h).choose_spec

structure State (I G : Type*) where
  current : Matching I G
  held : Finset G
  data : G → G → Option G
  work : ℕ

namespace State
variable {S : State I G}

def init (M : Matching I G) : State I G := ⟨M,∅,fun _ _ => none,0⟩

def ends (S : State I G) (U : Finset G) :=
  S.current.holes \ (U ∪ S.held)

def pool (S : State I G) (U : Finset G) := choices (S.ends U)

def collected (S : State I G) (x : I → G) (p : G × G) :=
  hole (pairing S.current x) p

def read (S : State I G) (x : I → G) (p : G × G) :=
  record S.current x (pairing S.current x) p

def next (S : State I G) (x : I → G) (p : G × G) : State I G :=
  ⟨swap S.current x p,insert (S.collected x p) S.held,
    Function.update S.data (S.collected x p) (S.read x p),
    S.work + (S.current.path x p.1 p.2).card⟩

structure Ready (S : State I G) (x : I → G) (U : Finset G) (m : ℕ) : Prop where
  ok : S.current.Valid x
  size : S.current.holes.card = m
  partners : U ⊆ S.current.holes
  kept : S.held ⊆ S.current.holes
  separate : Disjoint U S.held
  records : ∀ t ∈ S.held, Separate (S.data t)

theorem initial (ok : M.Valid x) (sub : U ⊆ M.holes) :
    (init M).Ready x U M.holes.card :=
  ⟨ok,rfl,sub,empty_subset _,disjoint_empty_right _ ,by simp [init]⟩

theorem Ready.half (a : S.Ready x U m) (room : 2*(U.card+S.held.card) ≤ m) :
    S.current.holes.card ≤ 2*(S.ends U).card := by
  have sub := union_subset a.partners a.kept
  rw [ends,card_sdiff_of_subset sub,card_union_of_disjoint a.separate,a.size]
  omega

theorem Ready.pos (a : S.Ready x U m) (room : 2*(U.card+S.held.card) ≤ m) (mp : 0 < m) :
    0 < (S.pool U).card := by
  rw [pool,choice_count]
  have h := a.half room
  have e := a.size
  exact Nat.mul_pos Fintype.card_pos (by omega)

omit [AddCommGroup G] in
theorem event (hp : p ∈ S.pool U) : p ∈ events S.current :=
  choice_subset sdiff_subset hp

theorem Ready.new (a : S.Ready x U m) (hp : p ∈ S.pool U) :
    S.collected x p ∉ U ∪ S.held := by
  obtain ⟨hs,outside⟩ := mem_sdiff.mp (mem_product.mp hp).2
  have paired : S.current.Reaches x p.1 p.2 (S.collected x p) :=
    (pair_ok a.ok _).reach hs
  intro mem
  have free := mem_holes.mp (union_subset a.partners a.kept mem)
  exact outside (paired.start_free free ▸ mem)

theorem Ready.child (a : S.Ready x U m) (hp : p ∈ S.pool U) :
    (S.next x p).Ready x U m := by
  have sample := event hp
  have ok := swap_valid a.ok sample
  have fresh := a.new hp
  obtain ⟨hs,outside⟩ := mem_sdiff.mp (mem_product.mp hp).2
  have old : U ∪ S.held ⊆ (S.next x p).current.holes := by
    intro v hv
    have free := mem_holes.mp (union_subset a.partners a.kept hv)
    exact mem_holes.mpr (flip_free a.ok (mem_holes.mp hs) free (fun e => outside (e ▸ hv)))
  refine ⟨ok,(swap_size a.ok sample).trans a.size,subset_union_left.trans old,
    insert_subset ?_ (subset_union_right.trans old),?_,?_⟩
  · obtain ⟨_,walk⟩ := pair_ok a.ok p.1 p.2 hs
    exact mem_holes.mpr walk.return_flip
  · apply disjoint_left.mpr
    intro t ht mem
    rcases mem_insert.mp mem with rfl | hit
    · exact fresh (mem_union_left _ ht)
    exact disjoint_left.mp a.separate ht hit
  · intro t ht
    rcases mem_insert.mp ht with eq | hit
    · rw [eq,next]
      simp only [Function.update_self]
      exact owner_sep ok _
    have ne : t ≠ S.collected x p := fun e => fresh (mem_union_right _ (e ▸ hit))
    rw [next]
    simp only [Function.update_of_ne ne]
    exact a.records t hit

theorem Ready.card (a : S.Ready x U m) (hp : p ∈ S.pool U) :
    (S.next x p).held.card = S.held.card + 1 :=
  card_insert_of_notMem (fun h => a.new hp (mem_union_right _ h))

end State
end ModularGame.Many
