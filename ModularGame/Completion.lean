module

public import ModularGame.Trace

@[expose] public section

/-!
# Completing the final label

The hole-update formula justifies swapping two sampled holes for the vertex
reported by a backward search. The final zero-sum argument also gives
a self-contained proof of Marshall Hall's theorem for finite abelian groups.
-/
open Finset
noncomputable section
namespace ModularGame
variable {I G : Type*} [AddCommGroup G]
namespace Matching
variable {M : Matching I G} {x : I → G} {h s t u : G} {i : I} {L : List I}

def empty (I G : Type*) [Zero G] : Matching I G := ⟨∅, fun _ => 0⟩

theorem empty_valid (x : I → G) : (empty I G).Valid x := by
  constructor <;> simp [empty]

variable [Fintype G] [DecidableEq G]

def holes (M : Matching I G) : Finset G := (M.used.image M.src)ᶜ

omit [AddCommGroup G] in
theorem mem_holes : s ∈ M.holes ↔ M.Free s := by
  simp [holes, Free]

theorem Valid.card_used_le (ok : M.Valid x) : M.used.card ≤ Fintype.card G := by
  rw [← card_image_iff.mpr ok.left]
  exact card_le_univ _

theorem Valid.card_holes (ok : M.Valid x) :
    M.holes.card = Fintype.card G - M.used.card := by
  rw [holes, card_compl, card_image_iff.mpr ok.left]

theorem empty_holes : (empty I G).holes = univ := by
  simp [empty, holes]

theorem Valid.two_holes (ok : M.Valid x) (le : M.used.card + 1 < Fintype.card G) :
    ∃ s t, M.Free s ∧ M.Free t ∧ s ≠ t := by
  have two : 1 < M.holes.card := by rw [ok.card_holes]; omega
  obtain ⟨s, hs, t, ht, st⟩ := one_lt_card.mp two
  exact ⟨s, t, mem_holes.mp hs, mem_holes.mp ht, st⟩

variable [DecidableEq I]

omit [Fintype G] [DecidableEq G] in
theorem Trace.return_free (q : M.Trace x h s L u) (ht : M.Free t) (hst : s ≠ t)
    (i : I) : (M.extend x h s t i).Free u := by
  have reach : M.Reaches x h s u := ⟨_, q.depth .stop⟩
  intro j hj he
  by_cases ji : j = i
  · subst j
    rw [extend_src] at he
    exact hst ((reach.start_free (he ▸ ht)).symm.trans he.symm)
  have old : j ∈ M.used := (mem_insert.mp hj).resolve_left ji
  rw [(extend_old ji).1] at he
  by_cases rh : M.Reaches x h s (M.src j)
  · rw [(flip_of_hit rh).1] at he
    exact q.stop j old he
  · rw [(flip_of_miss rh).1] at he
    exact rh (he.symm ▸ reach)

/-- Exactly the operation on the array of holes used for random sampling. -/
theorem Trace.holes_eq (q : M.Trace x h s L u) (ok : M.Valid x)
    (hs : M.Free s) (ht : M.Free t) (hst : s ≠ t) (hi : i ∉ M.used)
    (hh : h = x i + s + t) :
    (M.extend x h s t i).holes = insert u ((M.holes.erase s).erase t) := by
  have hem : t ∈ M.holes.erase s := mem_erase.mpr ⟨hst.symm, mem_holes.mpr ht⟩
  have hs' := mem_holes.mpr hs
  have hno : u ∉ (M.holes.erase s).erase t := by
    intro he
    obtain ⟨hne, hu⟩ := mem_erase.mp (mem_erase.mp he).2
    have reach : M.Reaches x h s u := ⟨_, q.depth .stop⟩
    exact hne (reach.start_free (mem_holes.mp hu))
  have ok' := extend_valid ok hs ht hst hi hh
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rw [mem_holes]
    rcases mem_insert.mp hz with rfl | hz
    · exact q.return_free ht hst i
    obtain ⟨hzt, hz'⟩ := mem_erase.mp hz
    obtain ⟨hzs, hz''⟩ := mem_erase.mp hz'
    exact extend_free ok hs (mem_holes.mp hz'') hzs hzt
  · rw [ok'.card_holes, extend_used, card_insert_of_notMem hi, card_insert_of_notMem hno,
      card_erase_of_mem hem, card_erase_of_mem hs', ok.card_holes]
    omega

/-- All proper partial assignments exist, without any condition on the labels. -/
theorem partial_exists (x : I → G) (A : Finset I) (lt : A.card < Fintype.card G) :
    ∃ M : Matching I G, M.Valid x ∧ M.used = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨empty I G, empty_valid x, rfl⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at lt
    obtain ⟨M, ok, rfl⟩ := ih (by omega)
    obtain ⟨s, t, hs, ht, hst⟩ := ok.two_holes lt
    exact ⟨_, extend_valid ok hs ht hst hi rfl, rfl⟩

variable [Fintype I]

def pending (M : Matching I G) : Finset I := M.usedᶜ

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem mem_pending : i ∈ M.pending ↔ i ∉ M.used := mem_compl

theorem Valid.pending_holes (ok : M.Valid x) (card : Fintype.card I = Fintype.card G) :
    M.pending.card = M.holes.card := by
  rw [pending, card_compl, card, ok.card_holes]

omit [Fintype G] [DecidableEq G] in
theorem pending_extend :
    (M.extend x h s t i).pending = M.pending.erase i := by
  ext j
  simp [pending]

omit [Fintype G] [DecidableEq G] in
theorem empty_pending : (empty I G).pending = univ := by simp [pending, empty]

/-- Fill the last missing output of a partial injection. -/
theorem complete_inj (card : Fintype.card I = Fintype.card G)
    (i : I) (f : I → G) (hinj : Set.InjOn f ↑(univ.erase i)) :
    ∃ p : I ≃ G, ∀ j, j ≠ i → p j = f j := by
  have hc : ((univ.erase i).image f)ᶜ.card = 1 := by
    rw [card_compl, card_image_iff.mpr hinj, card_erase_of_mem (mem_univ i), card_univ, card]
    have := Fintype.card_pos (α := G)
    omega
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((univ.erase i).image f)ᶜ.card by omega)
  have miss : ∀ j, j ≠ i → f j ≠ z := by
    intro j hji e
    exact mem_compl.mp hz (mem_image.mpr ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩, e⟩)
  let g := Function.update f i z
  have hg (j : I) (hj : j ≠ i) : g j = f j := Function.update_of_ne hj _ _
  have gi : g i = z := by simp [g]
  have inj : Function.Injective g := by
    intro a b e
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · rw [ha, gi, hg b hb] at e
      exact (miss b hb e.symm).elim
    · rw [hb, gi, hg a ha] at e
      exact (miss a ha e).elim
    · rw [hg a ha, hg b hb] at e
      exact hinj (mem_erase.mpr ⟨ha, mem_univ _⟩) (mem_erase.mpr ⟨hb, mem_univ _⟩) e
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj, card⟩), hg⟩

/-- Any valid state with just i left can be completed using the unused
source and the unused destination. -/
theorem Valid.finish (ok : M.Valid x) (card : Fintype.card I = Fintype.card G)
    (last : M.pending = {i}) (zero : ∑ j, x j = 0) :
    ∃ p q : I ≃ G, (∀ j, q j - p j = x j) ∧
      (∀ j ∈ M.used, p j = M.src j ∧ q j = M.dest x j) := by
  have he : M.used = univ.erase i := by
    ext j
    have e : j ∉ M.used ↔ j = i := by rw [← mem_pending, last, mem_singleton]
    simp only [mem_erase, mem_univ, and_true]
    exact not_iff_not.mp (by simpa only [not_not] using e)
  obtain ⟨p, hp⟩ := complete_inj card i M.src (he ▸ ok.left)
  obtain ⟨q, hq⟩ := complete_inj card i (M.dest x) (he ▸ ok.right)
  have other (j : I) (hj : j ≠ i) : q j - p j = x j := by
    rw [hp j hj, hq j hj, dest]
    abel
  refine ⟨p, q, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      have total : ∑ j, (q j - p j) = ∑ j, x j := by
        rw [sum_sub_distrib, zero]
        exact sub_eq_zero.mpr ((q.sum_comp id).trans (p.sum_comp id).symm)
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ x (mem_univ i)] at total
      rw [sum_congr rfl (fun k hk => other k (mem_erase.mp hk).1)] at total
      exact add_left_cancel total
    exact other j hj
  · intro j hj
    rw [he] at hj
    exact ⟨hp j (mem_erase.mp hj).1, hq j (mem_erase.mp hj).1⟩

end Matching

/-- Marshall Hall's theorem in ordered sum form, over every finite abelian group. -/
theorem hall [Fintype I] [Fintype G] (card : Fintype.card I = Fintype.card G)
    (x : I → G) :
    (∃ a b : I ≃ G, ∀ j, x j = a j + b j) ↔ ∑ j, x j = 0 := by
  classical
  constructor
  · rintro ⟨a, b, hab⟩
    let p : I ≃ G := b.trans (Equiv.neg G)
    have h (j : I) : x j = a j - p j := by
      change x j = a j - -b j
      rw [sub_neg_eq_add, hab]
    rw [sum_congr rfl (fun j _ => h j), sum_sub_distrib]
    exact sub_eq_zero.mpr ((a.sum_comp id).trans (p.sum_comp id).symm)
  · intro zero
    have pos : 0 < Fintype.card I := card.symm ▸ Fintype.card_pos (α := G)
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
    obtain ⟨M, ok, hm⟩ := Matching.partial_exists x (univ.erase i) (by
      rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
    have last : M.pending = {i} := by ext j; simp [Matching.pending, hm]
    obtain ⟨p, q, good, _⟩ := ok.finish card last zero
    refine ⟨q, p.trans (Equiv.neg G), fun j => ?_⟩
    change x j = q j + -p j
    rw [← sub_eq_add_neg, good]

theorem modular_criterion {n : ℕ} [NeZero n] (x : Fin n → ZMod n) :
    (∃ a b : Fin n ≃ ZMod n, ∀ j, x j = a j + b j) ↔ ∑ j, x j = 0 :=
  hall (by rw [Fintype.card_fin, ZMod.card]) x

end ModularGame
