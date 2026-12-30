import ModularGame.Prune
import ModularGame.Resources

/-!
# Packing four types of resource

Index the four resource partitions separately, even if a label
can occur in both pools. A representative is chosen for every
distinct endpoint. The retained walks have all four projections
injective and their partners in the protected set.
-/
open Finset
noncomputable section
namespace ModularGame.Many.Prune
open Endpoints

variable {J G : Type*} [DecidableEq G] [Fintype G]
  {A C : Finset J} {R : Fin 4 → J → G} {e : J → G}
  {E U H : Finset G} {Q B r : ℕ} {a : G → J}

def conflict (a : G → J) (R : Fin 4 → J → G) :=
  univ.filter (fun p : G × G => ∃ i, R i (a p.1) = R i (a p.2))

def fibre (E : Finset G) (a : G → J) (R : Fin 4 → J → G) (p : Fin 4 × G) :=
  E.filter (fun v => R p.1 (a v) = p.2)

theorem mirror (a : G → J) (R : Fin 4 → J → G) : Mirror (conflict a R) := by
  intro u v h
  obtain ⟨i,eq⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,i,eq.symm⟩

theorem cover (E : Finset G) (a : G → J) (R : Fin 4 → J → G) :
    Covered E (conflict a R) ∅ univ (fibre E a R) := by
  intro u hu v hv edge
  obtain ⟨i,eq⟩ := (mem_filter.mp edge).2
  exact Or.inr ⟨(i,R i (a v)),mem_univ _,mem_filter.mpr ⟨hu,eq⟩,mem_filter.mpr ⟨hv,rfl⟩⟩

theorem total (E : Finset G) (a : G → J) (R : Fin 4 → J → G) :
    ∑ p, (fibre E a R p).card = 4*E.card := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 4) : ∑ d, (fibre E a R (i,d)).card = E.card :=
    freq_sum E (fun v => R i (a v))
  simp [h]

omit [DecidableEq G] [Fintype G] in
theorem rep_inj (rep : ∀ v ∈ E, e (a v) = v) : Set.InjOn a ↑E :=
  fun _ hu _ hv eq => (rep _ hu).symm.trans ((congrArg e eq).trans (rep _ hv))

omit [Fintype G] in
theorem limited (ok : Valid A C e R Q) (rep : ∀ v ∈ E, e (a v) = v)
    (inside : ∀ v ∈ E, a v ∈ C) (p : Fin 4 × G) :
    (fibre E a R p).card ≤ Q := by
  apply le_trans _ (ok.low p.1 p.2)
  apply card_le_card_of_injOn a
  · intro v hv
    obtain ⟨mem,eq⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨inside v mem,eq⟩
  · exact (rep_inj rep).mono (filter_subset _ _)

variable [AddCommGroup G] [DecidableEq J]

def Flat (H : Finset G) (B : ℕ) :=
  ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ B

theorem place (ok : Valid A C e R Q) (pos : 0 < C.card) (up : 0 < U.card)
    (sub : U ⊆ H) (flat : Flat H B) (rp : 0 < r)
    (le : 4*(Q*H.card^2+B*Fintype.card G) ≤ Fintype.card G*r*U.card) :
    ∃ (h : G) (W : Finset J), W ⊆ A ∧ (∀ i, Set.InjOn (R i) ↑W) ∧ Set.InjOn e ↑W ∧
      (∀ j ∈ W, h-e j ∈ U) ∧
      C.card * U.card ≤ 256 * Fintype.card G * (1+4*r) * W.card := by
  let E := C.image e
  have count : E.card = C.card := card_image_iff.mpr ok.distinct
  have ep : 0 < E.card := by rwa [count]
  obtain ⟨j,hj⟩ := card_pos.mp pos
  have exists_rep (v : G) : ∃ t, v ∈ E → t ∈ C ∧ e t = v := by
    by_cases mem : v ∈ E
    · obtain ⟨t,ht,eq⟩ := mem_image.mp mem
      exact ⟨t,fun _ => ⟨ht,eq⟩⟩
    exact ⟨j,fun h => (mem h).elim⟩
  choose a pick using exists_rep
  have rep (v : G) (hv : v ∈ E) := (pick v hv).2
  have inside (v : G) (hv : v ∈ E) := (pick v hv).1
  have cap (p : Fin 4 × G) (_ : p ∈ univ) := limited ok rep inside p
  have none : ∑ h, (edges ∅ (eligible E U h)).card ≤ 0 := by simp [edges]
  have budget : allowance (Fintype.card G) H.card E.card B Q 4 0 ≤
      Fintype.card G*(r*(E.card*U.card)) := by
    unfold allowance
    linarith only [Nat.mul_le_mul_right E.card le]
  obtain ⟨_,h,S,_,old,partners,_,clean,size⟩ :=
    pack_resources ep up rp sub flat (mirror a R) (cover E a R) cap (total E a R).le none budget
  have kept : S.image a ⊆ C := image_subset_iff.mpr (fun _ hv => inside _ (old hv))
  refine ⟨h,S.image a,kept.trans ok.inside,?_,ok.distinct.mono kept,?_,?_⟩
  · intro i u hu v hv eq
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    by_contra ne
    exact clean hl hm (fun h => ne (congrArg a h)) (mem_filter.mpr ⟨mem_univ _,i,eq⟩)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [rep u (old hu)]
    exact partners u hu
  · rw [card_image_iff.mpr ((rep_inj rep).mono old),← count]
    exact size

end ModularGame.Many.Prune
