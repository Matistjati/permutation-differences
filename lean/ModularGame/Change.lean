import ModularGame.Execution

/-!
# Changing the holes without inserting an occurrence

Endpoints are paired with starts via backward traces. A simultaneous
change can be executed in any order, with exactly the original trace
for each selected endpoint.
-/
open Finset
noncomputable section
namespace ModularGame.Matching
variable {I G : Type*} [AddCommGroup G]
  {M : Matching I G} {x : I → G} {h s t u v : G} {L : List I}

@[simp] theorem flip_used : (M.flip x h s).used = M.used := rfl

theorem Trace.return_flip (q : M.Trace x h s L u) : (M.flip x h s).Free u := by
  have reach : M.Reaches x h s u := ⟨_, q.depth .stop⟩
  intro j hj he
  by_cases rh : M.Reaches x h s (M.src j)
  · rw [(flip_of_hit rh).1] at he
    exact q.stop j hj he
  · rw [(flip_of_miss rh).1] at he
    exact rh (he.symm ▸ reach)

private theorem Trace.keep_aux (q : M.Trace x h v L u) (ok : M.Valid x)
    (hs : M.Free s) (ht : M.Free t) (hts : t ≠ s)
    (r : M.Reaches x h t v) : (M.flip x h s).Trace x h v L u := by
  induction q with
  | @done v no =>
    apply Trace.done
    intro i hi he
    by_cases pi : M.Reaches x h s (M.src i)
    · rw [(flip_of_hit pi).2] at he
      exact hts (r.unique ok ht hs (he ▸ pi))
    · rw [(flip_of_miss pi).2] at he
      exact no i hi he
  | @step i hi L u _ ih =>
    have reach := (reaches_iff ok ht hi).mpr r
    have miss : ¬M.Reaches x h s (M.src i) := fun pi => hts (reach.unique ok ht hs pi)
    have next := ih reach
    rw [← (flip_of_miss miss).1] at next
    rw [← (flip_of_miss miss).2]
    exact .step (show i ∈ (M.flip x h s).used from hi) next

theorem Trace.keep (q : M.Trace x h t L u) (ok : M.Valid x)
    (hs : M.Free s) (ht : M.Free t) (hts : t ≠ s) :
    (M.flip x h s).Trace x h t L u :=
  q.keep_aux ok hs ht hts reaches_self

variable [Fintype G] [DecidableEq G]

def vacant (M : Matching I G) (x : I → G) := (M.used.image (M.dest x))ᶜ

def starts (M : Matching I G) (x : I → G) (h : G) := (M.used.image (M.head x h))ᶜ

theorem mem_starts : v ∈ M.starts x h ↔ ∀ i ∈ M.used, M.head x h i ≠ v := by
  simp [starts]

theorem starts_eq (M : Matching I G) (x : I → G) (h : G) :
    M.starts x h = (M.vacant x).image (fun r => h-r) := by
  ext v
  constructor
  · intro hv
    refine mem_image.mpr ⟨h-v, mem_compl.mpr ?_, sub_sub_cancel _ _⟩
    intro e
    obtain ⟨i, hi, he⟩ := mem_image.mp e
    exact mem_starts.mp hv i hi (by rw [head, he, sub_sub_cancel])
  · intro hv
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
    apply mem_starts.mpr
    intro i hi he
    exact mem_compl.mp hr (mem_image.mpr ⟨i, hi, sub_right_inj.mp he⟩)

theorem Valid.card_vacant (ok : M.Valid x) : (M.vacant x).card = M.holes.card := by
  rw [vacant, card_compl, card_image_iff.mpr ok.right, ok.card_holes]

theorem Valid.card_starts (ok : M.Valid x) (h : G) : (M.starts x h).card = M.holes.card := by
  rw [starts, card_compl, card_image_iff.mpr (ok.head_inj h), ok.card_holes]

theorem Trace.flip_holes (q : M.Trace x h s L u) (ok : M.Valid x) (hs : M.Free s) :
    (M.flip x h s).holes = insert u (M.holes.erase s) := by
  have hs' := mem_holes.mpr hs
  have hno : u ∉ M.holes.erase s := by
    intro he
    obtain ⟨ne, hu⟩ := mem_erase.mp he
    have reach : M.Reaches x h s u := ⟨_, q.depth .stop⟩
    exact ne (reach.start_free (mem_holes.mp hu))
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rw [mem_holes]
    rcases mem_insert.mp hz with rfl | hz
    · exact q.return_flip
    obtain ⟨hne, hz'⟩ := mem_erase.mp hz
    exact flip_free ok hs (mem_holes.mp hz') hne
  · rw [(flip_valid ok hs).card_holes, flip_used, ← ok.card_holes,
      card_insert_of_notMem hno, card_erase_of_mem hs']
    have := card_pos.mpr ⟨s, hs'⟩
    omega

/-- Only the values of the pairing on holes matter. -/
def Pairing (M : Matching I G) (x : I → G) (h : G) (f : G → G) : Prop :=
  ∀ s ∈ M.holes, ∃ L, M.Trace x h s L (f s)

theorem pairing_exists (ok : M.Valid x) (h : G) : ∃ f, M.Pairing x h f := by
  have aux : ∀ s, ∃ u, s ∈ M.holes → ∃ L, M.Trace x h s L u := by
    intro s
    by_cases hs : s ∈ M.holes
    · obtain ⟨L, u, q⟩ := trace_exists ok (mem_holes.mp hs) h
      exact ⟨u, fun _ => ⟨L, q⟩⟩
    exact ⟨s, fun e => (hs e).elim⟩
  choose f hf using aux
  exact ⟨f, hf⟩

variable {f : G → G}

theorem Pairing.reach (pair : M.Pairing x h f) (hs : s ∈ M.holes) :
    M.Reaches x h s (f s) := by
  obtain ⟨_, q⟩ := pair s hs
  exact ⟨_, q.depth .stop⟩

theorem Pairing.inj (pair : M.Pairing x h f) (ok : M.Valid x) :
    Set.InjOn f ↑M.holes := by
  intro a ha b hb he
  exact (pair.reach ha).unique ok (mem_holes.mp ha) (mem_holes.mp hb) (he.symm ▸ pair.reach hb)

theorem Pairing.image (pair : M.Pairing x h f) (ok : M.Valid x) :
    M.holes.image f = M.starts x h := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
    obtain ⟨_, q⟩ := pair s hs
    exact mem_starts.mpr q.stop
  · rw [ok.card_starts, card_image_iff.mpr (pair.inj ok)]

theorem Pairing.avoids (pair : M.Pairing x h f) {P : Finset G} (hp : P ⊆ M.holes) :
    Disjoint ((M.holes \ P).image f) P := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
  obtain ⟨hs', hn⟩ := mem_sdiff.mp hs
  exact hn ((pair.reach hs').start_free (mem_holes.mp (hp hv')) ▸ hv')

/-- A sequence of path reversals with the same reflection. -/
inductive Changes (x : I → G) (h : G) : Matching I G → Matching I G → ℕ → Prop
  | nil (M : Matching I G) : Changes x h M M 0
  | step {M N : Matching I G} {s u : G} {L : List I} {c : ℕ}
      (hs : M.Free s) (trace : M.Trace x h s L u)
      (rest : Changes x h (M.flip x h s) N c) : Changes x h M N (L.length+c)

variable {N : Matching I G} {c : ℕ}

omit [Fintype G] [DecidableEq G] in
theorem Changes.valid (run : Changes x h M N c) (ok : M.Valid x) : N.Valid x := by
  induction run with
  | nil => exact ok
  | step hs _ _ ih => exact ih (flip_valid ok hs)

omit [Fintype G] [DecidableEq G] in
theorem Changes.used (run : Changes x h M N c) : N.used = M.used := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => exact ih

private theorem changes_aux {S : Finset G} (ok : M.Valid x) (sub : S ⊆ M.holes)
    (traces : ∀ s ∈ S, ∃ L, M.Trace x h s L (f s)) :
    ∃ N, Changes x h M N (∑ s ∈ S, (M.path x h s).card) ∧
      N.holes = (M.holes \ S) ∪ S.image f := by
  induction S using Finset.induction_on generalizing M with
  | empty => exact ⟨M, by simpa using Changes.nil (x := x) (h := h) M, by simp⟩
  | @insert s S hs ih =>
    obtain ⟨L, q⟩ := traces s (mem_insert_self _ _)
    have free := mem_holes.mp (sub (mem_insert_self _ _))
    let K := M.flip x h s
    have old : S ⊆ M.holes := (subset_insert _ _).trans sub
    have avoid : f s ∉ S := by
      intro hin
      have reach : M.Reaches x h s (f s) := ⟨_, q.depth .stop⟩
      exact hs ((reach.start_free (mem_holes.mp (old hin))) ▸ hin)
    have next : S ⊆ K.holes := by
      intro t ht
      exact mem_holes.mpr (flip_free ok free (mem_holes.mp (old ht)) (fun e => hs (e ▸ ht)))
    have more : ∀ t ∈ S, ∃ L, M.Trace x h t L (f t) ∧ K.Trace x h t L (f t) := by
      intro t ht
      obtain ⟨R, r⟩ := traces t (mem_insert_of_mem ht)
      exact ⟨R, r, r.keep ok free (mem_holes.mp (old ht)) (fun e => hs (e ▸ ht))⟩
    have ok' : K.Valid x := flip_valid ok free
    obtain ⟨N, run, holes⟩ := ih ok' next (by
      intro t ht
      obtain ⟨R, _, hR⟩ := more t ht
      exact ⟨R, hR⟩)
    have sum : (∑ t ∈ S, (K.path x h t).card) = ∑ t ∈ S, (M.path x h t).card := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨R, a, b⟩ := more t ht
      exact (b.length_eq ok' (mem_holes.mp (next ht))).symm.trans
        (a.length_eq ok (mem_holes.mp (old ht)))
    refine ⟨N, ?_, ?_⟩
    · rw [sum_insert hs, ← q.length_eq ok free, ← sum]
      exact .step free q run
    · rw [holes, show K.holes = _ from q.flip_holes ok free, image_insert]
      ext z
      by_cases ze : z = f s
      · subst z
        simp [avoid]
      · simp [ze]
        tauto

theorem Pairing.change (pair : M.Pairing x h f) (ok : M.Valid x) {S : Finset G}
    (sub : S ⊆ M.holes) :
    ∃ N c, Changes x h M N c ∧ c ≤ M.used.card ∧ N.holes = (M.holes \ S) ∪ S.image f := by
  obtain ⟨N, run, holes⟩ := changes_aux ok sub (fun s hs => pair s (sub hs))
  exact ⟨N, _, run, sum_path_le ok h S id
    (fun s hs => mem_holes.mp (sub hs)) (Set.injOn_id _), holes⟩

/-- Add any selected starts to a protected set P of holes in one group. -/
theorem Pairing.add_starts (pair : M.Pairing x h f) (ok : M.Valid x) {P T : Finset G}
    (hp : P ⊆ M.holes) (sub : T ⊆ (M.holes \ P).image f) :
    ∃ N c, Changes x h M N c ∧ c ≤ M.used.card ∧ P ∪ T ⊆ N.holes := by
  let S := (M.holes \ P).filter (fun s => f s ∈ T)
  obtain ⟨N, c, run, le, holes⟩ := pair.change ok
    (show S ⊆ M.holes from (filter_subset _ _).trans sdiff_subset)
  refine ⟨N, c, run, le, ?_⟩
  rw [holes]
  intro z hz
  rcases mem_union.mp hz with p | t
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hp p,
      fun a => (mem_sdiff.mp (mem_filter.mp a).1).2 p⟩)
  · obtain ⟨s, hs, rfl⟩ := mem_image.mp (sub t)
    exact mem_union_right _ (mem_image.mpr ⟨s, mem_filter.mpr ⟨hs, t⟩, rfl⟩)

end ModularGame.Matching
