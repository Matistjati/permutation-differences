import ModularGame.Blend.Order
import ModularGame.Blend.Float
import ModularGame.Execution

/-!
# Dyadic blocks

Only fractional blocks are split and updated. Choosing entire blocks
can create at most two new outgoing edges per chosen block.
-/
open Finset
noncomputable section
namespace ModularGame.Blend
variable {G : Type*} [DecidableEq G] [Fintype G] {π : Equiv.Perm G}

def ones (u : G → ℚ) := univ.filter (fun i => u i = 1)
def partials (u : G → ℚ) := univ.filter (fun i => Fractional (u i))

namespace Line

def Flat (L : Line π) (w : ℕ) (u : G → ℚ) : Prop :=
  ∀ i j, L.part w i = L.part w j → u i = u j

def active (L : Line π) (w : ℕ) (u : G → ℚ) := (partials u).image (L.part w)

variable {L : Line π} {w : ℕ} {u : G → ℚ}

omit [DecidableEq G] in
theorem part_half (L : Line π) (w : ℕ) (i : G) : L.part w i / 2 = L.part (2*w) i := by
  rw [part, part, Nat.div_div_eq_div_mul, Nat.mul_comm w]

omit [DecidableEq G] in
theorem Flat.half (flat : L.Flat (2*w) u) : L.Flat w u := by
  intro i j e
  apply flat
  rw [← L.part_half, ← L.part_half, e]

omit [DecidableEq G] in
theorem active_half (L : Line π) (w : ℕ) (u : G → ℚ) :
    (L.active w u).card ≤ 2*(L.active (2*w) u).card := by
  have mapper : (L.active w u).card ≤ (range 2 ×ˢ L.active (2*w) u).card := by
    apply card_le_card_of_injOn (fun j => (j%2,j/2))
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), mem_image.mpr
        ⟨i, hi, (L.part_half w i).symm⟩⟩
    · intro i _ j _ he
      simp only [Prod.mk.injEq] at he
      omega
  rwa [card_product, card_range] at mapper

omit [DecidableEq G] in
theorem active_last (L : Line π) (u : G → ℚ) :
    (L.active 1 u).card = (partials u).card := by
  apply card_image_iff.mpr
  intro i _ j _ he
  exact L.inj (by simpa [part] using he)

omit [DecidableEq G] in
theorem Flat.active_iff (flat : L.Flat w u) (i : G) :
    L.part w i ∈ L.active w u ↔ Fractional (u i) := by
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := mem_image.mp h
    rw [← flat j i hj']
    exact (mem_filter.mp hj).2
  · intro h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem cut_step {v : G → ℚ} (pw : 0 < w)
    (flat : L.Flat w u) (flat' : L.Flat w v)
    (fixed : ∀ i, L.part w i ∉ L.active w u → v i = u i) :
    (cut π (ones v)).card ≤ (cut π (ones u)).card + 2*(L.active w u).card := by
  have keep (i : G) (hi : i ∈ ones u) : i ∈ ones v := by
    have e := (mem_filter.mp hi).2
    have h : L.part w i ∉ L.active w u := by
      rw [flat.active_iff, e]
      simp [Fractional]
    exact mem_filter.mpr ⟨mem_univ _, (fixed i h).trans e⟩
  let A := L.active w u
  let F (j : ℕ) := cut π (L.chunk w j)
  have sub : cut π (ones v) ⊆ cut π (ones u) ∪ A.biUnion F := by
    intro i hi
    obtain ⟨hv, out⟩ := mem_filter.mp hi
    by_cases h : L.part w i ∈ A
    · refine mem_union_right _ (mem_biUnion.mpr ⟨_,h,mem_filter.mpr
        ⟨L.chunk_mem.mpr rfl, ?_⟩⟩)
      intro hin
      exact out (mem_filter.mpr ⟨mem_univ _,
        (flat' (π i) i (L.chunk_mem.mp hin)).trans (mem_filter.mp hv).2⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, (fixed i h).symm.trans (mem_filter.mp hv).2⟩,
          fun hi' => out (keep _ hi')⟩)
  have bound : (A.biUnion F).card ≤ 2*A.card := by
    have le := sum_le_card_nsmul A (fun j => (F j).card) 2 (fun j _ => L.chunk_cut pw j)
    rw [smul_eq_mul, mul_comm] at le
    exact card_biUnion_le.trans le
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left bound _))

end Line
end ModularGame.Blend
