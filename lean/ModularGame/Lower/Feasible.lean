import ModularGame.Lower.Scale

/-!
# Feasibility at prescribed counts and the meaning of the minimum

The two orientations can be folded into one objective without changing
the ordered minimum. Feasibility is automatic when at least one label
has been assigned. At m=n it reduces to the requested support of the
zero-sum list.
-/
open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {M : Matching I G} {x : I → G} {X : Finset G}

theorem best_is_min (two : 1 < M.holes.card) (pos : X.Nonempty) (x : I → G) :
    (∃ a ∈ X, ∃ p ∈ M.holes.offDiag, first M x a p = best M x X) ∧
    ∀ a ∈ X, ∀ p ∈ M.holes.offDiag, best M x X ≤ first M x a p := by
  have lower (a : G) (ha : a ∈ X) (p : G × G) (hp : p ∈ M.holes.offDiag) :=
    (best_le (x:=x) ha hp).trans (show short M x a p ≤ first M x a p from min_le_left _ _)
  have ne : (X ×ˢ M.holes.offDiag).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (denom_pos two pos))
  obtain ⟨⟨a,p⟩,hp,minimal⟩ := exists_min_image _ (fun y => first M x y.1 y.2) ne
  obtain ⟨ha,hp⟩ := mem_product.mp hp
  refine ⟨⟨a,ha,p,hp,le_antisymm ?_ (lower a ha p hp)⟩,lower⟩
  apply le_best two pos
  intro b hb q hq
  obtain ⟨s,t,dis⟩ := mem_offDiag.mp hq
  exact le_min (minimal (b,q) (mem_product.mpr ⟨hb,hq⟩))
    (minimal (b,q.swap) (mem_product.mpr ⟨hb,mem_offDiag.mpr ⟨t,s,dis.symm⟩⟩))

variable (G) {m d : ℕ}

theorem feasible (lt : m < Fintype.card G) (pd : 1 ≤ d) (dm : d ≤ m) : Hard G m d 0 := by
  obtain ⟨H,_,hH⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset G).card by rw [card_univ]; exact lt.le)
  obtain ⟨D,sub,hD⟩ := exists_subset_card_eq (show d ≤ H.card by rwa [hH])
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < D.card)
  have rest : Hᶜ.Nonempty := card_pos.mp (by rw [card_compl,hH]; omega)
  obtain ⟨u,hu⟩ := rest
  let r (i : G) := if i ∈ D then i else v
  let corr := -(∑ i ∈ H, r i)
  let x (i : G) := if i ∈ H then r i else if i=u then corr else 0
  have zero : ∑ i, x i=0 := by
    rw [← sum_add_sum_compl H]
    have home : ∑ i ∈ H, x i = ∑ i ∈ H, r i := sum_congr rfl fun _ h => ite_eq_left h
    have away : ∑ i ∈ Hᶜ, x i = ∑ i ∈ Hᶜ, if i=u then corr else 0 :=
      sum_congr rfl fun _ h => ite_eq_right (mem_compl.mp h)
    rw [home,away,sum_ite_eq',ite_eq_left hu]
    exact add_neg_cancel _
  have image : H.image x = D := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      unfold x r
      rw [ite_eq_left hi]
      split <;> assumption
    · intro h
      exact mem_image.mpr ⟨a,sub h,by simp [x,r,sub h,h]⟩
  obtain ⟨M,ok,used⟩ := partial_exists x Hᶜ (by rw [card_compl,hH]; omega)
  have eq : M.pending = H := by rw [pending,used,compl_compl]
  exact ⟨x,M,zero,ok,by rw [← ok.pending_holes rfl,eq,hH],by rw [eq,image,hD],Nat.zero_le _⟩

theorem feasible_empty (d : ℕ) :
    Hard G (Fintype.card G) d 0 ↔
      ∃ x : G → G, (∑ i, x i)=0 ∧ (univ.image x).card=d := by
  constructor
  · rintro ⟨x,M,h,ok,holes,support,_⟩
    rw [ok.card_holes] at holes
    have empty : M.used=∅ := card_eq_zero.mp (by have := ok.card_used_le; omega)
    rw [pending,empty,compl_empty] at support
    exact ⟨x,h,support⟩
  · rintro ⟨x,h,s⟩
    exact ⟨x,empty _ _,h,empty_valid _,by rw [empty_holes,card_univ],by rw [empty_pending,s],
      Nat.zero_le _⟩

end ModularGame.Lower
