import ModularGame.AppendBound

/-!
# Assigning the supply units to holes

For each first destination choose an injection into the available
pairs of a hole and a copy number. The resulting hole loads are at
most the number of copies per hole.
-/
open Finset
noncomputable section
namespace ModularGame.Append
open Flow.Split
variable {J G : Type*} [Fintype J] [DecidableEq G] [AddCommGroup G]
  {D H : Finset G} {R : ℕ} {u : J → G}

theorem assign_units (bound : ∀ q, load u q ≤ supplyAt H D R q) :
    ∃ (t : J → G) (r : J → Fin R), (∀ i, t i ∈ H) ∧ (∀ i, u i-t i ∈ D) ∧
      Function.Injective (fun i => (u i,t i,r i)) := by
  let S (q : G) := H.filter (fun t => q-t ∈ D)
  have size (q : G) : Fintype.card {i // u i = q} ≤ Fintype.card (Fin R × ↥(S q)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_subtype]
    exact bound q
  let f (q : G) := (Function.Embedding.nonempty_of_card_le (size q)).some
  let pick (i : J) := f (u i) ⟨i,rfl⟩
  let t (i : J) := (pick i).2.val
  let r (i : J) := (pick i).1
  have membership (i : J) : t i ∈ H ∧ u i-t i ∈ D := mem_filter.mp (pick i).2.property
  have inj (q : G) (i j : J) (hi : u i = q) (hj : u j = q)
      (te : t i = t j) (re : r i = r j) : i = j := by
    have e (k : J) (hk : u k = q) :
        (f q ⟨k,hk⟩).1 = r k ∧ (f q ⟨k,hk⟩).2.val = t k := by
      clear hi hj
      subst q
      exact ⟨rfl,rfl⟩
    have a := e i hi
    have b := e j hj
    have eq : f q ⟨i,hi⟩ = f q ⟨j,hj⟩ := Prod.ext (a.1.trans (re.trans b.1.symm))
      (Subtype.ext (a.2.trans (te.trans b.2.symm)))
    exact congrArg Subtype.val ((f q).injective eq)
  refine ⟨t,r,fun i => (membership i).1,fun i => (membership i).2,?_⟩
  intro i j e
  have h := Prod.mk.inj e
  have g := Prod.mk.inj h.2
  exact inj (u j) i j h.1 rfl g.1 g.2

theorem allocate (bound : ∀ q, load u q ≤ supplyAt H D R q) :
    ∃ t : J → G, (∀ i, t i ∈ H) ∧ (∀ i, u i-t i ∈ D) ∧
      ∀ v, load t v ≤ D.card * R := by
  obtain ⟨t,r,mem,allowed,inj⟩ := assign_units bound
  refine ⟨t,mem,allowed,?_⟩
  intro v
  have e : (D ×ˢ (univ : Finset (Fin R))).card = D.card * R := by simp
  rw [← e]
  apply card_le_card_of_injOn (fun i => (u i - t i,r i))
  · intro i _
    exact mem_product.mpr ⟨allowed i,mem_univ _⟩
  · intro i hi j hj eq
    obtain ⟨d,r'⟩ := Prod.mk.inj eq
    have te := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    rw [te] at d
    exact inj (Prod.ext (sub_left_inj.mp d) (Prod.ext te r'))

end ModularGame.Append
