import ModularGame.Fast
import ModularGame.Cells
import ModularGame.Schedule

/-!
# Unconditional finite-group traces

Translated cells discharge the remaining combinatorial window hypotheses.
This is a proof of existence of the short supports. Efficiently constructing
the group's order and the corresponding prefix queries is a separate
implementation argument.
-/
open Finset
noncomputable section
namespace ModularGame

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {L : ℕ} {x : I → G}

theorem Dense.finite_windows (x : I → G) (pl : 0 < L) : Dense.Windows x L := by
  intro H Y count _
  by_cases large : L^2 ≤ Y.card
  · obtain ⟨H', hold, ch⟩ := exists_subset_card_eq (show Y.card ≤ H.card by omega)
    obtain ⟨C,hc,S,hs,cc,cs,Q,R,sq,sr,pairs,triples⟩ :=
      Cells.choose Y H' x rfl ch (by positivity) large
    have q : Dense.sums S ⊆ Q := by
      intro v hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      obtain ⟨a,b,_⟩ := mem_offDiag.mp hp
      exact pairs _ a _ b
    have r : Dense.targets S C x ⊆ R := by
      intro z hz
      obtain ⟨⟨i,u⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hi,hu⟩ := mem_product.mp hp
      obtain ⟨⟨s,t⟩,hst,he⟩ := mem_image.mp (mem_filter.mp hu).1
      obtain ⟨a,b,_⟩ := mem_offDiag.mp hst
      change s+t = u at he
      change x i + u ∈ R
      rw [← he, ← add_assoc]
      exact triples i hi s a t b
    rw [min_eq_right large, max_eq_left large]
    exact ⟨S,hs.trans hold,C,hc,cs,cc,
      (Nat.mul_le_mul_left _ (card_le_card q)).trans sq,
      (Nat.mul_le_mul_left _ (card_le_card r)).trans sr⟩
  · obtain ⟨S,hs,cs⟩ := exists_subset_card_eq (show L^2 ≤ H.card by omega)
    have bound (T : Finset G) : L^2*T.card ≤ 12*Fintype.card G*L^2 := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by omega))
    rw [max_eq_right (by omega), min_eq_left (by omega)]
    exact ⟨S,hs,Y,Subset.rfl,cs,rfl,bound _,bound _⟩

namespace Cells

/-- Give members of R the first |R| codes and assign the others
different larger codes. -/
def code (R : Finset G) (v : G) : ℕ :=
  if h : v ∈ R then (R.equivFin ⟨v,h⟩).val else R.card + (Fintype.equivFin G v).val

omit [AddCommGroup G] in
theorem code_bound {R : Finset G} {v : G} (h : v ∈ R) : code R v < R.card := by
  rw [code,dite_eq_left h]
  exact Fin.isLt _

omit [AddCommGroup G] in
theorem code_inj (R : Finset G) : Function.Injective (code R) := by
  intro a b eq
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · rw [code,code,dite_eq_left ha,dite_eq_left hb] at eq
    exact congrArg Subtype.val (R.equivFin.injective (Fin.ext eq))
  · have := code_bound ha
    rw [eq, code, dite_eq_right hb] at this
    omega
  · have := code_bound hb
    rw [← eq, code, dite_eq_right ha] at this
    omega
  · rw [code,code,dite_eq_right ha,dite_eq_right hb] at eq
    exact (Fintype.equivFin G).injective (Fin.ext (Nat.add_left_cancel eq))

end Cells

variable [DecidableEq I] [Fintype I]

theorem finite_windows (x : I → G) (card : Fintype.card I = Fintype.card G) : HasWindows x := by
  intro M m k ok start three _ hk
  have mn : m ≤ Fintype.card G := start.ge.trans ((card_le_univ _).trans card.le)
  have ch : M.holes.card = m := (ok.pending_holes card).symm.trans start
  have two : 2 ≤ k := hk ▸ size_two mn three
  have km : k ≤ m := hk ▸ size_le
  obtain ⟨C,hc,S,hs,cc,cs,Q,R,_,sr,_,triples⟩ :=
    Cells.choose M.pending M.holes x start ch (by omega) km
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨s,h₁⟩ := card_pos.mp (by omega : 0 < S.card)
  have pos := card_pos.mpr (show R.Nonempty from ⟨_,triples i hi s h₁ s h₁⟩)
  let d := Nat.log 2 R.card + 1
  let f (a : Triple I G) := Cells.code R (x a.1 + a.2.1 + a.2.2)
  let g := Function.invFun (Cells.code R)
  have low : R.card < 2^d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have high : 2^d ≤ 2*R.card := by
    unfold d
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pos.ne')
  have shared : ∀ y, Common x (g y) (fun a => f a = y) := by
    intro y a ha
    change f a = y at ha
    rw [← ha]
    exact (Function.leftInverse_invFun (Cells.code_inj R) _).symm
  have narrow : m*2^d ≤ 24*Fintype.card G*k := by
    calc
      _ ≤ m*(2*R.card) := Nat.mul_le_mul_left _ high
      _ = 2*(m*R.card) := by ring
      _ ≤ 2*(12*Fintype.card G*k) := Nat.mul_le_mul_left _ sr
      _ = _ := by ring
  have cheap : k*d ≤ 5*Fintype.card G := by
    rw [hk]
    exact size_depth (by omega) (high.trans ((Nat.mul_le_mul_left 2 (card_le_univ R)).trans
      (by omega)))
  refine ⟨C,hc,S,hs,cc,cs,⟨f,g,0,d,shared,narrow,cheap⟩,?_⟩
  intro a ha
  obtain ⟨hc',off⟩ := mem_product.mp ha
  obtain ⟨hs',ht',_⟩ := mem_offDiag.mp off
  exact ⟨Nat.zero_le _, by
    change f a < 0 + 2^d
    rw [zero_add]
    exact (Cells.code_bound (triples _ hc' _ hs' _ ht')).trans low⟩

/-- The elementary finite-group schedule in the charge model. -/
theorem elementary_abelian (card : Fintype.card I = Fintype.card G)
    (x : I → G) (zero : ∑ i, x i = 0) :
    ∃ (N : Matching I G) (c z : ℕ),
      Schedule x (Matching.empty I G) N c z ∧ Matching.Exec x (Matching.empty I G) N c ∧
      N.pending.card = 1 ∧ c ≤ z ∧
      (z : ℝ) ≤ 960004 * (Fintype.card G : ℝ) * √(Fintype.card G : ℝ) ∧
      ∃ a b : I ≃ G, (∀ i, x i = a i + b i) ∧
        ∀ i ∈ N.used, a i = N.dest x i ∧ b i = -N.src i := by
  have pos : 0 < (Matching.empty I G).pending.card := by
    rw [Matching.empty_pending, card_univ, card]
    exact Fintype.card_pos
  obtain ⟨N,c,z,s⟩ :=
    schedule_exists (finite_windows x card) card (Matching.empty_valid x) pos
  obtain ⟨e,last,le,h⟩ := s.initial card
  exact ⟨N,c,z,s,e,last,le,h,s.complete card zero⟩

/-- The fast finite-group construction, with no subroutine hypotheses.
The bound is on the mathematical charges defined by the schedule. -/
theorem fast_abelian (card : Fintype.card I = Fintype.card G)
    (x : I → G) (zero : ∑ i, x i = 0) :
    ∃ (L : ℕ) (N : Matching I G) (z : ℕ),
      CubeScale (Fintype.card G) L ∧ Assembly.Build (Blend.blender card x L) N z ∧
      z ≤ fastBudget (Fintype.card G) L ∧
      ∃ a b : I ≃ G, (∀ i, x i = a i + b i) ∧
        ∀ i ∈ N.used, a i = N.dest x i ∧ b i = -N.src i := by
  obtain ⟨L, size⟩ := cube_scale_exists (Fintype.card_pos (α := G))
  obtain ⟨N,z,run,work,result⟩ :=
    fast_of_windows size card (Dense.finite_windows x size.pos) zero
  exact ⟨L,N,z,size,run,work,result⟩

end ModularGame
