import ModularGame.Owner

/-!
# Point probabilities for collected owners

For a fixed label and requested owner, each previously free
destination permits at most two draws. One preserves the old
edge and the other reverses it.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching Mixing

variable {G I : Type*} [AddCommGroup G]
  {M : Matching I G} {x : I → G} {v d t h s : G}

theorem origins (ok : M.Valid x) (hs : M.Free s)
    (hit : owner (M.flip x h s) x (t+d) = some v) :
    Uses M x v (t+d) ∨ Uses M x (h-t-d) (h-v) := by
  obtain ⟨i,hi,src,dest⟩ := (owner_eq (flip_valid ok hs)).mp hit
  by_cases onPath : M.Reaches x h s (M.src i)
  · right
    refine ⟨i,hi,?_,?_⟩
    · rw [← (flip_of_hit onPath).2,head,dest]
      abel
    · rw [← src,(flip_of_hit onPath).1,head,sub_sub_cancel]
  · left
    rw [(flip_of_miss onPath).1] at src
    rw [Matching.dest,(flip_of_miss onPath).1] at dest
    exact ⟨i,hi,src,dest⟩

variable [Fintype G] [DecidableEq G] {P : Finset G}
  {f : G → G → G} {p q : G × G}

def hole (f : G → G → G) (p : G × G) := f p.1 p.2
def vacancy (f : G → G → G) (p : G × G) := p.1 - hole f p

def record (M : Matching I G) (x : I → G) (f : G → G → G) (p : G × G) (d : G) :=
  owner (swap M x p) x (hole f p + d)

theorem vacant_mem (pair : ∀ h, M.Pairing x h (f h)) (hp : p ∈ events M) :
    vacancy f p ∈ M.vacant x := by
  obtain ⟨_,trace⟩ := pair p.1 p.2 (mem_product.mp hp).2
  apply mem_compl.mpr
  intro hit
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  exact trace.stop i hi (by rw [head,eq,vacancy,sub_sub_cancel]; rfl)

theorem determine (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (hp : p ∈ events M) (hq : q ∈ events M) (z : vacancy f p = vacancy f q)
    (h : p.1 = q.1 ∨ hole f p = hole f q) : p = q := by
  have axis : p.1 = q.1 := by
    rcases h with eq | eq
    · exact eq
    · rw [vacancy,vacancy,eq] at z
      exact sub_left_inj.mp z
  have t : hole f p = hole f q := by
    rw [vacancy,vacancy,axis] at z
    exact sub_right_inj.mp z
  unfold hole at t
  rw [axis] at t
  exact Prod.ext axis ((pair q.1).inj ok (mem_product.mp hp).2 (mem_product.mp hq).2 t)

theorem point (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : P ⊆ M.holes) (d v : G) :
    ((choices P).filter (fun p => record M x f p d = some v)).card ≤ 2*M.holes.card := by
  classical
  let S := (choices P).filter (fun p => record M x f p d = some v)
  have sample {p : G × G} (hp : p ∈ S) : p ∈ events M :=
    choice_subset sub (mem_filter.mp hp).1
  let A := S.filter (fun p => Uses M x v (hole f p+d))
  let B := S.filter (fun p => Uses M x (vacancy f p-d) (p.1-v))
  have cover : S ⊆ A ∪ B := by
    intro p hp
    have hs := mem_holes.mp (mem_product.mp (sample hp)).2
    rcases origins ok hs (mem_filter.mp hp).2 with one | two
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,one⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,two⟩)
  have a : A.card ≤ (M.vacant x).card := by
    apply card_le_card_of_injOn (vacancy f)
      (fun p hp => vacant_mem pair (sample (mem_filter.mp hp).1))
    intro p hp q hq z
    obtain ⟨hp',one⟩ := mem_filter.mp hp
    obtain ⟨hq',two⟩ := mem_filter.mp hq
    exact determine ok pair (sample hp') (sample hq') z
      (Or.inr (add_right_cancel (one.unique ok two)))
  have b : B.card ≤ (M.vacant x).card := by
    apply card_le_card_of_injOn (vacancy f)
      (fun p hp => vacant_mem pair (sample (mem_filter.mp hp).1))
    intro p hp q hq z
    obtain ⟨hp',one⟩ := mem_filter.mp hp
    obtain ⟨hq',two⟩ := mem_filter.mp hq
    rw [z] at one
    exact determine ok pair (sample hp') (sample hq') z
      (Or.inl (sub_left_inj.mp (one.unique ok two)))
  rw [two_mul,← ok.card_vacant]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add a b))

end ModularGame.Many
