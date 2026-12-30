import ModularGame.Long.Plan

/-!
# Resource loads for the separate families of tags
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples

variable {V G I J A : Type*} [DecidableEq G] [DecidableEq V] [Fintype J] [DecidableEq A]
  {Z : Finset G} {d ℓ c : ℕ}

theorem concat_cap {s : J → Finset V} {t : J → Finset A}
    (a : ∀ v, (crowd s v).card ≤ d) (b : ∀ v, (crowd t v).card ≤ d)
    (v : V ⊕ A) :
    (crowd (fun i => (s i).disjSum (t i)) v).card ≤ d := by
  cases v with
  | inl v => simpa only [crowd,inl_mem_disjSum] using a v
  | inr v => simpa only [crowd,inr_mem_disjSum] using b v

theorem identity_cap {z : J → V} (low : Low (selected J V) d z) (v : V) :
    (crowd (fun i => {z i}) v).card ≤ d := by
  classical
  have eq : ((crowd (fun i => {z i}) v).card:ℝ) = Samples.load (selected J V) z v := by
    simp [crowd,Samples.load,selected,flag,eq_comm]
  exact Nat.cast_le.mp (eq.trans_le (low v))

namespace Series

variable {P : Series I G J V ℓ}

theorem tag_cap {z : Append.Draw J Z} (load : ∀ v, (crowd P.tags v).card ≤ d)
    (low : Low (selected J ↥Z) d z) (v : V ⊕ ↥Z) :
    (crowd (P.allTags z) v).card ≤ d := concat_cap load (identity_cap low) v

omit [Fintype J] [DecidableEq G] [DecidableEq V] in
theorem tag_size (small : ∀ i, (P.tags i).card+1 ≤ c) (z : Append.Draw J Z) (i : J) :
    (P.allTags z i).card ≤ c := by
  rw [allTags,card_disjSum,card_singleton]
  exact small i

end Series
end ModularGame.Long
