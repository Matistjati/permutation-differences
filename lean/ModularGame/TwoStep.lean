import ModularGame.Stored
import ModularGame.FourResources

/-!
# Two-exchange walks with distinct resources

A walk is indexed by a collected hole, a first label and a second
label. Its endpoint is the recorded owner plus the second label.
Sampling with rejection until the target is reached gives a set of
distinct endpoints with resource loads at most Q. Fourier packing
then makes every resource injective across the chosen walks.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching

abbrev Step (G : Type*) := (G × G) × G

def resource {G : Type*} [AddCommGroup G] (i : Fin 4) (p : Step G) :=
  if i = 0 then p.1.1 else if i = 1 then p.1.2 else if i = 2 then p.2 else p.1.1 + p.1.2

variable {G I : Type*} [AddCommGroup G] [DecidableEq G]
  {U X Y T H : Finset G} {A : Finset (Step G)}
  {n k Q F Δ B r : ℕ}

theorem cap (sub : A ⊆ (T ×ˢ X) ×ˢ Y) (lx : T.card ≤ X.card) (ly : T.card ≤ Y.card)
    (i : Fin 4) (v : G) : freq A (resource i) v ≤ X.card*Y.card := by
  have inside {p : Step G} (hp : p ∈ A) : p.1.1 ∈ T ∧ p.1.2 ∈ X ∧ p.2 ∈ Y := by
    obtain ⟨hl,hr⟩ := mem_product.mp (sub hp)
    obtain ⟨t,a⟩ := mem_product.mp hl
    exact ⟨t,a,hr⟩
  have same {p q : Step G} (hp : p ∈ A.filter (fun p => resource i p = v))
      (hq : q ∈ A.filter (fun q => resource i q = v)) :
      resource i p = resource i q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  by_cases first : i = 0
  · rw [← card_product]
    apply card_le_card_of_injOn (fun p => (p.1.2,p.2))
    · exact fun _ hp => mem_product.mpr (inside (mem_filter.mp hp).1).2
    · intro p hp q hq eq
      have e := same hp hq
      simp only [resource,first,ite_true] at e
      exact Prod.ext (Prod.ext e (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  by_cases last : i = 2
  · apply le_trans _ (Nat.mul_le_mul_left _ ly)
    rw [mul_comm X.card,← card_product]
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hp => (mem_product.mp (sub (mem_filter.mp hp).1)).1
    · intro p hp q hq eq
      have e := same hp hq
      rw [last] at e
      exact Prod.ext eq e
  apply le_trans _ (Nat.mul_le_mul_right _ lx)
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (p.1.1,p.2))
  · intro p hp
    obtain ⟨t,_,y⟩ := inside (mem_filter.mp hp).1
    exact mem_product.mpr ⟨t,y⟩
  · intro p hp q hq eq
    obtain ⟨t,y⟩ := Prod.mk.inj eq
    have e := same hp hq
    refine Prod.ext (Prod.ext t ?_) y
    by_cases second : i = 1
    · simpa only [resource,ite_eq_right first,ite_eq_left second] using e
    simpa only [resource,ite_eq_right first,ite_eq_right second,ite_eq_right last,t,
      add_right_inj] using e

def loss (F : ℕ) := 90+10*F

theorem normalized {a b e : ℕ} (np : 0 < n) (wide : Q ≤ a*b)
    (low : Q*Δ ≤ F*b^2) (limit : k*Q ≤ n)
    (raw : n*e ≤ 10*k*State.energyUnit n k a b Δ) :
    Q*e ≤ loss F*k*(a*b)^2 := by
  apply Nat.le_of_mul_le_mul_left _ np
  have z := Nat.mul_le_mul_left Q raw
  unfold State.energyUnit at z
  unfold loss
  linarith only [z,Nat.mul_le_mul_left (n*k*a*b) wide,
    Nat.mul_le_mul_left (n*k*a^2) low,Nat.mul_le_mul_left (k*(a*b)^2) limit]

def denominator (n F r : ℕ) := 64*loss F*256*n*(1+4*r)

variable [Fintype G] {S : State I G} {x : I → G}

theorem occupied (good : S.Quality x X Y k Δ) (eq : S.held.card = k)
    (many : k*X.card ≤ 2*(S.active x X).card)
    (kp : 0 < k) (lx : k ≤ X.card) (ly : k ≤ Y.card) (qp : 0 < Q)
    (wide : Q ≤ X.card*Y.card) (low : Q*Δ ≤ F*Y.card^2) (limit : k*Q ≤ Fintype.card G)
    (up : 0 < U.card) (sub : U ⊆ H) (flat : Prune.Flat H B) (rp : 0 < r)
    (le : 4*(Q*H.card^2+B*Fintype.card G) ≤ Fintype.card G*r*U.card) :
    ∃ (h : G) (W : Finset (Step G)), W ⊆ S.active x X ×ˢ Y ∧
      (∀ i, Set.InjOn (resource (G:=G) i) ↑W) ∧ Set.InjOn S.endpoint ↑W ∧
      (∀ j ∈ W, h-S.endpoint j ∈ U) ∧
      k*Q*U.card ≤ denominator (Fintype.card G) F r * W.card := by
  have raw := (Nat.mul_le_mul_left (Fintype.card G) (S.energy_le x X Y)).trans good.1
  have bound := normalized Fintype.card_pos wide low limit raw
  have size : k*(X.card*Y.card) ≤ 2*(S.active x X ×ˢ Y).card := by
    rw [card_product]
    linarith only [Nat.mul_le_mul_right Y.card many]
  have subA : S.active x X ×ˢ Y ⊆ (S.held ×ˢ X) ×ˢ Y :=
    product_subset_product ((filter_subset _ _).trans (filter_subset _ _)) Subset.rfl
  have caps := cap subA (by rwa [eq]) (by rwa [eq])
  obtain ⟨C,ok,full⟩ := Prune.select (by unfold loss; omega) qp kp (qp.trans_le wide)
    size bound caps
  have pos := Nat.pos_of_mul_pos_left ((Nat.mul_pos kp qp).trans_le full)
  obtain ⟨h,W,sel,inj,ends,clear,gain⟩ := Prune.place ok pos up sub flat rp le
  refine ⟨h,W,sel,inj,ends,clear,?_⟩
  unfold denominator
  linarith only [Nat.mul_le_mul_right U.card full,Nat.mul_le_mul_left (64*loss F) gain]

end ModularGame.Many
