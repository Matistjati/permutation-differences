import ModularGame.Ranks.Mirror

/-!
# Positions inside a sorted subset of the order
-/
open Finset
noncomputable section
namespace ModularGame.Ranks
open Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G] {h c : ℕ} {S : Finset G}
  {L : Ladder G h c} {x y : G}

def place (L : Ladder G h c) (S : Finset G) (x : G) :=
  (S.filter fun z => L.rank z < L.rank x).card

theorem place_mono (S : Finset G) (le : L.rank x ≤ L.rank y) :
    place L S x ≤ place L S y := by
  apply card_le_card
  intro z hz
  obtain ⟨mem,low⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem,low.trans_le le⟩

theorem place_lt (L : Ladder G h c) (hx : x ∈ S) : place L S x < S.card := by
  refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (h hx)).2

theorem place_strict (hx : x ∈ S) (lt : L.rank x < L.rank y) :
    place L S x < place L S y := by
  refine card_lt_card ⟨?_,fun h => ?_⟩
  · intro z hz
    obtain ⟨mem,low⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem,low.trans lt⟩
  exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hx,lt⟩))).2

theorem place_inj (L : Ladder G h c) (S : Finset G) : Set.InjOn (place L S) S := by
  intro x hx y hy eq
  rcases lt_trichotomy (L.rank x) (L.rank y) with l|e|g
  · exact ((place_strict hx l).ne eq).elim
  · exact L.rank.injective e
  exact ((place_strict hy g).ne eq.symm).elim

theorem place_cut (L : Ladder G h c) (S : Finset G) (a : ℕ) :
    ∃ b : ℕ, b ≤ Fintype.card G ∧ ∀ x, a ≤ place L S x ↔ b ≤ (L.rank x).val := by
  let T := univ.filter (fun x => a ≤ place L S x)
  by_cases pos : T.Nonempty
  · obtain ⟨y,hy,low⟩ := exists_min_image T L.rank pos
    refine ⟨(L.rank y).val,(L.rank y).isLt.le,fun x => ⟨?_,?_⟩⟩
    · exact fun le => low x (mem_filter.mpr ⟨mem_univ _,le⟩)
    exact fun le => (mem_filter.mp hy).2.trans (place_mono S (show L.rank y ≤ L.rank x from le))
  exact ⟨_,le_rfl,fun x => iff_of_false
    (fun le => pos ⟨x,mem_filter.mpr ⟨mem_univ _,le⟩⟩) (L.rank x).isLt.not_ge⟩

end ModularGame.Ranks
