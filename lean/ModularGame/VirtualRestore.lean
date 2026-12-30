import ModularGame.VirtualCut

/-!
# Restoring the postponed arcs

The first reflection may exchange the type of the vacancy at a
last vertex. If a postponed arc could consume the new incoming
vacancy, the vertex was already isolated before the reversal.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype G]
  {M N : Matching I G} {x y : I → G} {h k v : G} {c : ℕ}
  {B : Finset (Triple I G)} {start : Triple I G → G} {trail : Triple I G → List I}
  {a : Triple I G} {i j : I}

def restore (M N : Matching I G) (x y : I → G) (B : Finset (Triple I G))
    (start : Triple I G → G) (trail : Triple I G → List I) : Matching I G :=
  ⟨M.used,fun i => if i ∈ postponed M x y B start trail then (M.exchange x y).src i else N.src i⟩

omit [Fintype G] in
theorem placed (hi : i ∈ postponed M x y B start trail) :
    (restore M N x y B start trail).src i = (M.exchange x y).src i ∧
    (restore M N x y B start trail).head y h i = M.head x h i := by
  have eq : (restore M N x y B start trail).src i = (M.exchange x y).src i := ite_eq_left hi
  refine ⟨eq,?_⟩
  rw [head,dest,eq]
  exact congrArg (h-·) (exchange_dest M x y i)

omit [Fintype G] in
theorem retained (hi : i ∉ postponed M x y B start trail) :
    (restore M N x y B start trail).src i = N.src i ∧
    (restore M N x y B start trail).head y h i = N.head y h i := by
  have eq : (restore M N x y B start trail).src i = N.src i := ite_eq_right hi
  exact ⟨eq,by rw [head,dest,eq]; rfl⟩

abbrev Stage (M N : Matching I G) (x y : I → G) (h : G) (B : Finset (Triple I G))
    (start : Triple I G → G) (trail : Triple I G → List I) (c : ℕ) :=
  Opened (cut M x y B start trail) N y h (B.image start) (guards M x h B) c

theorem Stage.old (op : Stage M N x y h B start trail c)
    (hi : i ∈ M.used) (out : i ∉ postponed M x y B start trail) : i ∈ N.used := by
  rw [op.run.used]
  exact cut_mem.mpr ⟨hi,out⟩

namespace Family

theorem restored (r : Family M x y h k B start trail) (ok : M.Valid x)
    (op : Stage M N x y h B start trail c) : (restore M N x y B start trail).Valid y := by
  have valid := op.run.valid (r.cut_valid ok)
  have clear (i : I) (hi : i ∈ postponed M x y B start trail) :
      M.head x h i ∈ N.starts y h :=
    op.clear _ (r.cut_clear ok hi).1 (r.cut_clear ok hi).2
  have heads : Set.InjOn (restore M N x y B start trail |>.head y h) ↑M.used := by
    intro i hi j hj eq
    by_cases pi : i ∈ postponed M x y B start trail <;>
      by_cases pj : j ∈ postponed M x y B start trail
    · rw [(placed pi).2,(placed pj).2] at eq
      exact ok.head_inj h hi hj eq
    · rw [(placed pi).2,(retained pj).2] at eq
      exact (mem_starts.mp (clear _ pi) _ (op.old hj pj) eq.symm).elim
    · rw [(retained pi).2,(placed pj).2] at eq
      exact (mem_starts.mp (clear _ pj) _ (op.old hi pi) eq).elim
    · rw [(retained pi).2,(retained pj).2] at eq
      exact valid.head_inj h (op.old hi pi) (op.old hj pj) eq
  refine ⟨?_,fun _ hi _ hj eq => heads hi hj (congrArg (h-·) eq)⟩
  intro i hi j hj eq
  by_cases pi : i ∈ postponed M x y B start trail <;>
    by_cases pj : j ∈ postponed M x y B start trail
  · rw [(placed (h:=h) pi).1,(placed (h:=h) pj).1] at eq
    exact (r.layout ok).inj (mem_filter.mp pi).1 (mem_filter.mp pj).1 eq
  · rw [(placed (h:=h) pi).1,(retained (h:=h) pj).1] at eq
    exact (op.free _ (mem_filter.mp pi).2 _ (op.old hj pj) eq.symm).elim
  · rw [(retained (h:=h) pi).1,(placed (h:=h) pj).1] at eq
    exact (op.free _ (mem_filter.mp pj).2 _ (op.old hi pi) eq).elim
  · rw [(retained (h:=h) pi).1,(retained (h:=h) pj).1] at eq
    exact valid.left (op.old hi pi) (op.old hj pj) eq

theorem restored_closed (r : Family M x y h k B start trail) (ok : M.Valid x)
    (op : Stage M N x y h B start trail c) :
    (restore M N x y B start trail).Closed y h (guards M x h B) := by
  intro i hi
  by_cases hit : i ∈ postponed M x y B start trail
  · rw [(placed (h:=h) hit).1,(placed hit).2]
    have eq := r.transfer_closed ok i hi
    rwa [head,exchange_dest] at eq
  · rw [(retained (h:=h) hit).1,(retained hit).2]
    exact op.run.closed (r.cut_closed ok) i (op.old hi hit)

theorem restore_free (r : Family M x y h k B start trail) (ok : M.Valid x)
    (op : Stage M N x y h B start trail c)
    (clear : guards M x h B v ∨ v ∈ ends B) (free : N.Free v) :
    (restore M N x y B start trail).Free v := by
  intro i hi eq
  by_cases hit : i ∈ postponed M x y B start trail
  · rw [(placed (h:=h) hit).1] at eq
    have old := (mem_filter.mp hit).1
    rcases clear with guard | last
    · exact r.transferred ok old (eq.symm ▸ guard)
    exact disjoint_left.mp (r.layout ok).apart (mem_image_of_mem _ old) (eq.symm ▸ last)
  rw [(retained (h:=h) hit).1] at eq
  exact free _ (op.old hi hit) eq

theorem restore_partner (r : Family M x y h k B start trail) (ok : M.Valid x)
    (op : Stage M N x y h B start trail c) (ha : a ∈ B) :
    (restore M N x y B start trail).Free a.2.1 :=
  r.restore_free ok op (Or.inl (partner_guard ha))
    (op.protect _ (partner_guard ha) (r.cut_hole ok ha))

theorem restore_vacancy (r : Family M x y h k B start trail) (ok : M.Valid x)
    (op : Stage M N x y h B start trail c) (hv : v ∈ ends B) :
    (restore M N x y B start trail).Vacancy y h v := by
  by_cases free : N.Free v
  · exact Or.inl (r.restore_free ok op (Or.inr hv) free)
  have out : v ∉ B.image start := fun t => free (op.free _ t)
  have old := r.cut_terminal ok hv out
  have openEnd := (op.run.vacancy (r.cut_valid ok) (Or.inl old)).resolve_left free
  right
  apply mem_starts.mpr
  intro i hi eq
  by_cases hit : i ∈ postponed M x y B start trail
  · rw [(placed hit).2] at eq
    have prev := (r.cut_clear ok hit).1
    exact free (op.run.isolated old (eq ▸ prev)).1
  rw [(retained hit).2] at eq
  exact mem_starts.mp openEnd _ (op.old hi hit) eq

end Family
end ModularGame.Virtual
