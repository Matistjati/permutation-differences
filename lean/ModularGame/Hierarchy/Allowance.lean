import ModularGame.Hierarchy.Drop
import ModularGame.Harmonic

/-!
# Allowances for a frequent subset

A single invariant covers the preliminary and halving phases.
Inside the frequent set it applies the allowance at twice the
new parameter, except in the preliminary phase. Outside that set
the input frequencies are always upper bounds.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy
open Few

structure Profile (G : Type*) [Fintype G] (L : ℕ) where
  f : G → ℕ
  Y : Finset G
  total : ∑ d, f d = Fintype.card G
  small : Y.card ≤ L
  frequent : Fintype.card G ≤ (∑ d ∈ Y, f d) * L

variable {G : Type*} [Fintype G] {L D B : ℕ}

def Profile.h (P : Profile G L) := ∑ d ∈ P.Y, P.f d

theorem Profile.hp [Nonempty G] (P : Profile G L) : 0 < P.h :=
  Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le P.frequent)

theorem Profile.lp [Nonempty G] (P : Profile G L) : 0 < L :=
  Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le P.frequent)

variable [DecidableEq G] [AddCommGroup G] {P : Profile G L}
  {M N : State G} {r w : ℕ}

def Profile.extra (P : Profile G L) (D : ℕ) (d : G) :=
  if d ∈ P.Y then (D*P.f d) ⌈/⌉ P.h else 0

def Profile.allow (P : Profile G L) (D : ℕ) (d : G) := P.f d + P.extra D d

omit [AddCommGroup G] in
theorem Profile.base (P : Profile G L) (D : ℕ) (d : G) : P.f d ≤ P.allow D d :=
  Nat.le_add_right _ _

theorem Profile.mono (P : Profile G L) (le : D ≤ B) (d : G) :
    P.allow D d ≤ P.allow B d := by
  apply Nat.add_le_add_left
  unfold extra
  split
  · rw [ceilDiv_le_iff_le_mul P.hp,mul_comm P.h]
    exact (Nat.mul_le_mul_right _ le).trans (ceil_lower P.hp _)
  exact le_rfl

theorem Profile.round (P : Profile G L) (D : ℕ) :
    D ≤ ∑ d, P.extra D d ∧ ∑ d, P.extra D d ≤ D + L := by
  have eq : ∑ d, P.extra D d = ∑ d ∈ P.Y, (D*P.f d) ⌈/⌉ P.h := by
    unfold extra
    rw [sum_ite_mem,univ_inter]
  rw [eq]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ P.hp
    rw [sum_mul]
    apply le_trans _ (sum_le_sum (s:=P.Y) fun d _ => ceil_lower P.hp (D*P.f d))
    rw [← mul_sum]
    exact le_rfl
  apply Nat.le_of_mul_le_mul_right _ P.hp
  rw [sum_mul]
  apply (sum_le_sum (s:=P.Y) fun d _ => ceil_upper (D*P.f d) P.h).trans
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ P.small) _

theorem Profile.allow_total (P : Profile G L) (D : ℕ) :
    Fintype.card G+D ≤ ∑ d, P.allow D d ∧ ∑ d, P.allow D d ≤ Fintype.card G+D+L := by
  unfold allow
  rw [sum_add_distrib,P.total]
  obtain ⟨le,ge⟩ := P.round D
  omega

def Limit (P : Profile G L) (D : ℕ) (M : State G) :=
  ∀ d, M.count d ≤ P.allow (2*D) d ∨ (D = Fintype.card G ∧ d ∈ P.Y)

theorem Limit.preserve (limit : Limit P D M) (op : Improves M N (P.allow D) r w) :
    Limit P D N := by
  intro d
  rcases limit d with le|h
  · left
    have := op.mono d
    unfold State.gap at this
    have := P.mono (show D ≤ 2*D by omega) d
    omega
  exact Or.inr h

theorem Limit.outside (limit : Limit P D M) (d : G) (outside : d ∉ P.Y) :
    M.gap (P.allow D) d = 0 := by
  have bound := (limit d).resolve_right (fun h => outside h.2)
  unfold State.gap
  simp [Profile.allow,Profile.extra,outside] at bound ⊢
  exact Nat.sub_eq_zero_of_le bound

theorem Limit.reduce (limit : Limit P D M) :
    M.error (P.allow D) = ∑ d ∈ P.Y, M.gap (P.allow D) d := by
  symm
  exact sum_subset (subset_univ _) (fun d _ out => limit.outside d out)

theorem supply {D : ℕ} (f : G → ℕ) (enough : D ≤ ∑ d, f d) :
    ∃ x : ℕ → G, ∀ d, freq (range D) x d ≤ f d := by
  obtain ⟨a⟩ : Nonempty (Fin D ↪ Σ d, Fin (f d)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma])
  let x (i : ℕ) := if hi : i<D then (a ⟨i,hi⟩).1 else 0
  let y (i : ℕ) := if hi : i<D then (a ⟨i,hi⟩).2.val else 0
  refine ⟨x,?_⟩
  intro d
  unfold freq
  apply le_trans _ (card_range (f d)).le
  apply card_le_card_of_injOn y
  · intro i hi
    obtain ⟨mem,eq⟩ := mem_filter.mp hi
    have lt := mem_range.mp mem
    rw [show d = _ from eq.symm,show x i = _ from dite_eq_left lt]
    exact mem_range.mpr (by rw [show y i = _ from dite_eq_left lt]; exact Fin.isLt _)
  intro i hi j hj eq
  obtain ⟨mi,ei⟩ := mem_filter.mp hi
  obtain ⟨mj,ej⟩ := mem_filter.mp hj
  have li := mem_range.mp mi
  have lj := mem_range.mp mj
  have fst : (a ⟨i,li⟩).1 = (a ⟨j,lj⟩).1 := by
    simpa [x,li,lj] using ei.trans ej.symm
  have snd : (a ⟨i,li⟩).2.val = (a ⟨j,lj⟩).2.val := by simpa [y,li,lj] using eq
  have pair : a ⟨i,li⟩ = a ⟨j,lj⟩ := by
    generalize a ⟨i,li⟩ = u, a ⟨j,lj⟩ = v at fst snd ⊢
    rcases u with ⟨u,i⟩
    rcases v with ⟨v,j⟩
    change u=v at fst
    subst v
    exact congrArg (Sigma.mk u) (Fin.ext snd)
  exact congrArg Fin.val (a.injective pair)

theorem Profile.deficits (P : Profile G L) (D : ℕ) (M : State G) :
    ∃ x, Deficit M (P.allow D) x D := by
  apply supply
  have le : (∑ d, P.allow D d) ≤ ∑ d, (M.count d + (P.allow D d - M.count d)) :=
    sum_le_sum (fun d _ => by omega)
  rw [sum_add_distrib] at le
  have mass : (∑ d, M.count d) = M.S.card := by
    rw [show (∑ d, M.count d) = _ from sum_card_fiberwise_eq_card_filter M.S univ M.label]
    simp
  have := card_le_univ M.S
  have := (P.allow_total D).1
  omega

end ModularGame.Hierarchy
