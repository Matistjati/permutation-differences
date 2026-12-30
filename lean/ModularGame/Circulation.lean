import ModularGame.Random
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Integral circulations from cut inequalities

Expand every arc into one token per unit of capacity. Match each
token to a token leaving its head, allowing a nonrequired token
to match itself when unused. Hall's condition reduces to the cut
inequalities. The expansion proves existence only.
-/
open Finset
noncomputable section
namespace ModularGame.Flow

structure Network (V E : Type*) where
  tail : E → V
  head : E → V
  cap : E → ℕ
  required : E → Bool

namespace Network
variable {V E : Type*} (N : Network V E)

abbrev Token := Σ e : E, Fin (N.cap e)

variable [Fintype E] [DecidableEq E] [DecidableEq V]

def lower (W : Finset V) :=
  ∑ e, if N.required e ∧ N.tail e ∉ W ∧ N.head e ∈ W then N.cap e else 0

def upper (W : Finset V) :=
  ∑ e, if N.tail e ∈ W ∧ N.head e ∉ W then N.cap e else 0

structure Circulation (f : E → ℕ) : Prop where
  bounded : ∀ e, f e ≤ N.cap e
  forced : ∀ e, N.required e → f e = N.cap e
  conserved : ∀ v, (∑ e, if N.head e = v then f e else 0) =
    ∑ e, if N.tail e = v then f e else 0

def fits (i j : N.Token) := N.head i.1 = N.tail j.1 ∨ (i=j ∧ N.required i.1 = false)

omit [DecidableEq E] [DecidableEq V] in
theorem lift_card (P : E → Prop) [DecidablePred P] :
    (univ.filter (fun t : N.Token => P t.1)).card =
      ∑ e, if P e then N.cap e else 0 := by
  rw [← Nat.cast_id (univ.filter (fun t : N.Token => P t.1)).card,
    ← sum_boole, Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  by_cases he : P e <;> simp [he]

theorem hall_condition (cuts : ∀ W, N.lower W ≤ N.upper W) (S : Finset N.Token) :
    S.card ≤ (univ.filter (fun j => ∃ i ∈ S, N.head i.1 = N.tail j.1 ∨
      (i=j ∧ N.required i.1 = false)) : Finset N.Token).card := by
  let W := S.image (fun i => N.head i.1)
  let Y := univ.filter (fun j : N.Token => ∃ i ∈ S, N.head i.1 = N.tail j.1 ∨
    (i=j ∧ N.required i.1 = false))
  let need := univ.filter (fun t : N.Token =>
    N.required t.1 ∧ N.tail t.1 ∉ W ∧ N.head t.1 ∈ W)
  let out := univ.filter (fun t : N.Token => N.tail t.1 ∈ W ∧ N.head t.1 ∉ W)
  have size : need.card ≤ out.card := by
    unfold need out
    rw [N.lift_card (fun e => N.required e ∧ N.tail e ∉ W ∧ N.head e ∈ W),
      N.lift_card (fun e => N.tail e ∈ W ∧ N.head e ∉ W)]
    exact cuts W
  have inside (t : N.Token) (h : N.tail t.1 ∈ W) : t ∈ Y := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,i,hi,Or.inl eq⟩
  have sub : out ⊆ Y := fun t ht => inside t (mem_filter.mp ht).2.1
  have cover : S ⊆ need ∪ (Y \ out) := by
    intro t ht
    have mem : N.head t.1 ∈ W := mem_image_of_mem _ ht
    have no : t ∉ out := fun h => (mem_filter.mp h).2.2 mem
    by_cases h : N.tail t.1 ∈ W
    · exact mem_union_right _ (mem_sdiff.mpr ⟨inside t h,no⟩)
    cases e : N.required t.1 with
    | true => exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,h,mem⟩)
    | false =>
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,t,ht,Or.inr ⟨rfl,e⟩⟩,no⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have eq := card_sdiff_add_card_eq_card sub
  change S.card ≤ Y.card
  omega

theorem matching (cuts : ∀ W, N.lower W ≤ N.upper W) :
    ∃ p : Equiv.Perm N.Token, ∀ i, N.fits i (p i) := by
  let r (i j : N.Token) := N.head i.1 = N.tail j.1 ∨ (i=j ∧ N.required i.1 = false)
  let : DecidableRel r := fun i j => by unfold r; infer_instance
  obtain ⟨p,inj,ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
    (N.hall_condition cuts)
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨inj,rfl⟩),ok⟩

def unit (p : Equiv.Perm N.Token) (i : N.Token) : ℕ :=
  if N.head i.1 = N.tail (p i).1 then 1 else 0

def flow (p : Equiv.Perm N.Token) (e : E) := ∑ b : Fin (N.cap e), N.unit p ⟨e,b⟩

omit [DecidableEq E] in
theorem expand (p : Equiv.Perm N.Token) (vertex : E → V) (v : V) :
    (∑ e, if vertex e = v then N.flow p e else 0) =
      ∑ i : N.Token, if vertex i.1 = v then N.unit p i else 0 := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  by_cases he : vertex e = v <;> simp [he,flow]

omit [DecidableEq E] [Fintype E] in
theorem stable {p : Equiv.Perm N.Token} (ok : ∀ i, N.fits i (p i)) (i : N.Token) :
    N.unit p i = N.unit p (p i) := by
  by_cases fixed : i = p i
  · exact congrArg (N.unit p) fixed
  · have a := (ok i).resolve_right (fun h => fixed h.1)
    have b := (ok (p i)).resolve_right (fun h => fixed (p.injective h.1))
    simp [unit,a,b]

omit [DecidableEq E] in
theorem realizes {p : Equiv.Perm N.Token} (ok : ∀ i, N.fits i (p i)) :
    N.Circulation (N.flow p) := by
  constructor
  · intro e
    unfold flow
    apply le_trans (b:=∑ _ : Fin (N.cap e), 1)
    · apply sum_le_sum
      intro i _
      unfold unit
      split <;> omega
    · simp
  · intro e forced
    have one (i : Fin (N.cap e)) : N.unit p ⟨e,i⟩ = 1 := by
      have eq := (ok ⟨e,i⟩).resolve_right (fun h => by
        have no : N.required e = false := h.2
        simp [forced] at no)
      rw [unit,ite_eq_left eq]
    simp [flow,one]
  · intro v
    rw [N.expand p N.head v, N.expand p N.tail v,
      ← Equiv.sum_comp p (fun i : N.Token => if N.tail i.1 = v then N.unit p i else 0)]
    apply sum_congr rfl
    intro i _
    by_cases active : N.head i.1 = N.tail (p i).1
    · rw [active,N.stable ok i]
    · have off : N.unit p i = 0 := by rw [unit,ite_eq_right active]
      simp only [← N.stable ok i,off,ite_self]

omit [DecidableEq E] in
theorem circulation (cuts : ∀ W, N.lower W ≤ N.upper W) :
    ∃ f, N.Circulation f := by
  classical
  obtain ⟨p,ok⟩ := N.matching cuts
  exact ⟨_,N.realizes ok⟩

end Network
end ModularGame.Flow
