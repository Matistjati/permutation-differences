import ModularGame.Hierarchy.Potential
import ModularGame.Relabel

/-!
# Final deletion, occurrence restoration and completion

After the last phase, trim any remaining excess and leave at
least one missing source so the zero sum completion lemma
applies uniformly. This convention costs at most one extra
single insertion.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy
open Few

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {M : State G} {L D h : ℕ} {P : Profile G L}

theorem State.trim (M : State G) (f : G → ℕ) :
    ∃ U ⊆ M.S, M.S.card ≤ U.card + M.error f ∧ ∀ d, freq U M.label d ≤ f d := by
  by_cases zero : M.error f = 0
  · exact ⟨M.S,Subset.refl _,Nat.le_add_right _ _,State.zero zero⟩
  obtain ⟨v,hv,step⟩ := single_drop (Nat.pos_of_ne_zero zero)
  let N := State.mk (M.S.erase v) M.σ
  have eq : N.S.card+1=M.S.card := card_erase_add_one (mem_filter.mp hv).1
  have le : N.error f+1 ≤ M.error f := step.progress
  obtain ⟨U,sub,count,cap⟩ := N.trim f
  exact ⟨U,sub.trans (erase_subset _ _),by omega,cap⟩
termination_by M.error f
decreasing_by exact le

theorem State.leftover (clean : M.error (P.allow D) = 0) :
    M.error P.f ≤ D+L := by
  apply le_trans _ (P.round D).2
  apply sum_le_sum
  intro d _
  exact Nat.sub_le_iff_le_add'.mpr (State.zero clean d)

def index (U : Finset G) : Matching G G := ⟨U,id⟩

omit [Fintype G] [DecidableEq G] in
theorem State.valid (M : State G) (U : Finset G) : (index U).Valid M.label := by
  refine ⟨fun _ _ _ _ e => e,?_⟩
  intro a _ b _ eq
  apply M.σ.injective
  change a + (M.σ a - a) = b + (M.σ b - b) at eq
  simpa only [add_sub_cancel] using eq

variable {I : Type*} [DecidableEq I] [Fintype I] {x : I → G} {a b : I ≃ G} {t : ℕ}

def Finish (M : State G) (L : ℕ) (x : I → G) (a b : I ≃ G) (t : ℕ) :=
  ∃ U ⊆ M.S, Fintype.card G-U.card ≤ M.holes+2*L+1 ∧
    Retire.Completion (index U) M.label x a b t ∧
    t ≤ (Fintype.card G-U.card)*Fintype.card G

omit [DecidableEq G] in
theorem Finish.result (f : Finish M L x a b t) : ∀ i, x i = a i + b i := by
  obtain ⟨_,_,_,ok,_⟩ := f
  exact ok.1

theorem Finish.cost (f : Finish M L x a b t) (g : G → ℕ) (D h : ℕ) :
    (t:ℝ) ≤ value M g L D h := by
  obtain ⟨U,_,holes,_,work⟩ := f
  have bound : t ≤ Fintype.card G*(M.holes+2*L+1) := by
    rw [mul_comm]
    exact work.trans (Nat.mul_le_mul_right _ holes)
  apply (Nat.cast_le.mpr bound).trans
  rw [Nat.cast_mul]
  unfold value
  have := credit_nonneg (rate (Fintype.card G) L h) (M.error g)
  have := credit_nonneg (3*L) (M.error g)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (credit_nonneg _ _))
    (Nat.cast_nonneg _)).trans ((le_add_of_nonneg_left (credit_nonneg _ _)).trans
    (le_add_of_nonneg_right (by positivity)))

theorem finish (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (counts : ∀ d, P.f d = freq univ x d)
    (clean : M.error (P.allow D) = 0) (last : D ≤ L) :
    ∃ a b t, Finish M L x a b t := by
  obtain ⟨U,sub,card,cap⟩ := M.trim P.f
  let V := U.erase 0
  have ok := M.valid V
  have eq : (index V).holes.card = Fintype.card G-V.card := ok.card_holes
  have pos : 0 < (index V).holes.card :=
    card_pos.mpr ⟨0,by simp [Matching.holes,index,V]⟩
  have le (d : G) : amount M.label (index V).used d ≤ amount x univ d := by
    have old := cap d
    rw [counts] at old
    exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans old
  obtain ⟨a,b,t,solved,work⟩ := Retire.complete size zero ok pos le
  refine ⟨a,b,t,V,(erase_subset _ _).trans sub,?_,solved,by rwa [eq] at work⟩
  have extra := State.leftover clean
  have bound : U.card ≤ V.card+1 := by
    apply le_trans _ (card_insert_le 0 V)
    apply card_le_card
    intro i hi
    rcases eq_or_ne i 0 with same | diff
    · exact mem_insert.mpr (.inl same)
    exact mem_insert_of_mem (mem_erase.mpr ⟨diff,hi⟩)
  unfold State.holes
  omega

end ModularGame.Hierarchy
