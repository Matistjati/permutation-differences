import ModularGame.Long.Prune
import ModularGame.OrderProbability
import ModularGame.Representatives

/-!
# Resource sets and extra edges on the representative endpoints

The tags include the start, the first packet, the appended label and
a list identity where applicable. Visits to internal vertices are
handled as extra edges. The marks may overestimate the actual marks
left after loop deletion.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Endpoints

variable {J V G : Type*} [DecidableEq G] [DecidableEq V] [DecidableEq J]
  {E H S : Finset G} {r : G → J} {f : J → G} {tags : J → Finset V}
  {X : Finset (J × J)} {L : J → Finset G} {c d b k A R : ℕ}

def sharing (E : Finset G) (r : G → J) (tags : J → Finset V) (X : Finset (J × J)) :=
  Append.extra E r X ∪ E.offDiag.filter (fun p => ¬ Disjoint (tags (r p.1)) (tags (r p.2)))

def occur (E : Finset G) (r : G → J) (tags : J → Finset V) (v : V) :=
  E.filter (fun w => v ∈ tags (r w))

theorem sharing_mirror (E : Finset G) (r : G → J) (tags : J → Finset V) (sym : Mirror X) :
    Mirror (sharing E r tags X) := by
  intro a b h
  rcases mem_union.mp h with old | new
  · obtain ⟨p,q⟩ := mem_filter.mp old
    obtain ⟨u,v,ne⟩ := mem_offDiag.mp p
    exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨v,u,ne.symm⟩,sym _ _ q⟩)
  obtain ⟨p,q⟩ := mem_filter.mp new
  obtain ⟨u,v,ne⟩ := mem_offDiag.mp p
  exact mem_union_right _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨v,u,ne.symm⟩,fun h => q h.symm⟩)

theorem sharing_cover [Fintype V] (E : Finset G) (r : G → J) (tags : J → Finset V)
    (X : Finset (J × J)) :
    Covered E (sharing E r tags X) (Append.extra E r X) univ (occur E r tags) := by
  intro a ha b hb hit
  rcases mem_union.mp hit with old | new
  · exact Or.inl old
  obtain ⟨v,x,y⟩ := not_disjoint_iff.mp (mem_filter.mp new).2
  exact Or.inr ⟨v,mem_univ _,mem_filter.mpr ⟨ha,x⟩,mem_filter.mpr ⟨hb,y⟩⟩

omit [DecidableEq J] [DecidableEq G] in
theorem occur_cap [Fintype J] (rep : ∀ w ∈ E, f (r w) = w) (cap : ∀ v, (crowd tags v).card ≤ d)
    (v : V) : (occur E r tags v).card ≤ d := by
  apply le_trans _ (cap v)
  apply card_le_card_of_injOn r
  · exact fun _ ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  exact (Append.rep_inj rep).mono (filter_subset _ _)

omit [DecidableEq J] [DecidableEq G] in
theorem occur_total [Fintype V] (E : Finset G) (r : G → J)
    (small : ∀ i, (tags i).card ≤ c) :
    ∑ v, (occur E r tags v).card ≤ c*E.card := by
  have eq (v : V) : (occur E r tags v).card =
      ∑ w ∈ E, if v ∈ tags (r w) then 1 else 0 := by simp [occur]
  simp only [eq]
  rw [sum_comm]
  have line (w : G) (_ : w ∈ E) :
      ∑ v, (if v ∈ tags (r w) then 1 else 0 : ℕ) ≤ c := by simpa using small (r w)
  simpa [mul_comm] using sum_le_sum line

variable [AddCommGroup G] [Fintype G] {a : G} {seen : J → Finset G}

structure Compatible (H : Finset G) (f : J → G) (r : G → J) (tags : J → Finset V)
    (seen L : J → Finset G) (a : G) (S : Finset G) : Prop where
  finish : ∀ w ∈ S, f (r w) = w
  holes : ∀ w ∈ S, a-w ∈ H
  safe : ∀ w ∈ S, ∀ u ∈ S, a-u ∉ L (r w)
  resources : (↑S : Set G).PairwiseDisjoint (fun w => tags (r w))
  vertices : (↑S : Set G).PairwiseDisjoint (fun w => seen (r w))

omit [DecidableEq J] [Fintype G] [DecidableEq V] [DecidableEq G] in
theorem Compatible.subset {T : Finset G} (p : Compatible H f r tags seen L a S) (sub : T ⊆ S) :
    Compatible H f r tags seen L a T :=
  ⟨fun _ h => p.finish _ (sub h),fun _ h => p.holes _ (sub h),
    fun _ h _ g => p.safe _ (sub h) _ (sub g),
    fun _ h _ g => p.resources (sub h) (sub g),fun _ h _ g => p.vertices (sub h) (sub g)⟩

theorem compatible [Fintype J] (rep : ∀ w ∈ E, f (r w) = w)
    (out : Marks.Result E H (L ∘ r) (sharing E r tags (clash seen)) R a S) :
    Compatible H f r tags seen L a S := by
  refine ⟨fun w hw => rep w (out.sub hw),out.holes,out.safe,?_,?_⟩
  · intro w hw u hu ne
    by_contra hit
    exact out.clear hw hu ne (mem_union_right _ (mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨out.sub hw,out.sub hu,ne⟩,hit⟩))
  intro w hw u hu ne
  exact clash_disjoint (fun h => ne (Append.rep_inj rep (out.sub hw) (out.sub hu) h))
    (fun hit => out.clear hw hu ne (mem_union_left _ (mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨out.sub hw,out.sub hu,ne⟩,hit⟩)))

variable [Fintype J] [Fintype V] {Z : Finset G} {u : J → G} {z : Append.Draw J Z}

theorem board (rep : ∀ w ∈ E, Append.endpoint u z (r w) = w)
    (ep : 0 < E.card) (hp : 0 < H.card) (rp : 0 < R)
    (flat : ∀ χ ≠ 0, ‖spectrum H χ‖^2 ≤ A)
    (mark : ∀ i, (L i).card ≤ b) (low : 4*b ≤ H.card)
    (cap : ∀ v, (crowd tags v).card ≤ d) (small : ∀ i, (tags i).card ≤ c)
    (score : Append.score H u (clash seen) z ≤ k)
    (budget : Marks.cost (Fintype.card G) H.card E.card A d c k b ≤
      Fintype.card G * (R*(E.card*H.card))) :
    3/8 ≤ packRate E H (L ∘ r) (sharing E r tags (clash seen)) R := by
  apply pack_rate ep hp
  exact (Marks.pack ep hp rp flat (fun w _ => mark (r w)) low
    (sharing_mirror E r tags (clash_symm seen)) (sharing_cover E r tags (clash seen))
    (fun v _ => occur_cap rep cap v) (occur_total E r small)
    ((Append.extra_bound Subset.rfl rep (clash seen)).trans score) budget).1

omit [Fintype V] in
theorem board_order (rep : ∀ w ∈ E, f (r w) = w)
    (ep : 0 < E.card) (hp : 0 < H.card)
    {σ : Equiv.Perm ↥(Marks.remain E H (L ∘ r) a)}
    (clean : CleanOrder E H (L ∘ r) (sharing E r tags (clash seen)) R a σ)
    (run : After (Marks.remain E H (L ∘ r) a) (Marks.graph E H (L ∘ r)
      (sharing E r tags (clash seen)) a)
      (firstSet _ (Marks.graph E H (L ∘ r) (sharing E r tags (clash seen)) a) σ) S) :
    Compatible H f r tags seen L a S ∧
    E.card*H.card ≤ 512*Fintype.card G*(1+8*R)*S.card := by
  have h := clean_scan ep hp (sharing_mirror E r tags (clash_symm seen)) clean run
  exact ⟨compatible rep h,h.size⟩

end ModularGame.Long
