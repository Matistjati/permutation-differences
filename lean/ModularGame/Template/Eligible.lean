import ModularGame.Template.Supply
import ModularGame.TradeRetry
import ModularGame.Excess

/-!
# Building the held pool by exchanges

Exclude every value in Y, a harmless strengthening of the paper's
eligibility test since Y has at most L/64 elements. The incoming
value may already occur in X if another copy is available.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M N : State G} {X : Finset G} {a d j i : G}

def freeCopy (P : Problem G) (M : State G) (X : Finset G) (a : G) :=
  freq X id a < P.g a - M.count a

theorem free_copy (ok : Within P M) (small : X.card < P.p) (held : Held P M X) :
    ∃ a, freeCopy P M X a := by
  by_contra! h
  have z : (∑ d, (P.g d-M.count d-freq X id d)) = 0 := by
    exact sum_eq_zero fun d _ => Nat.sub_eq_zero_of_le (le_of_not_gt (h d))
  have := left held
  have := P.pool_le.trans ok.low
  omega

def barred (P : Problem G) (X : Finset G) (a : G) := insert a (P.Y ∪ X)

def cheapValues (P : Problem G) (X : Finset G) (a : G) :=
  univ.filter (fun d => P.g d ≤ P.M ∧ d ∉ barred P X a)

def eligible (P : Problem G) (M : State G) (X : Finset G) (a : G) :=
  M.S.filter (fun i => M.label i ∈ cheapValues P X a)

theorem eligible_mem (ok : Within P M) (h : i ∈ eligible P M X a) :
    i ∈ M.S ∧ M.label i ≠ a ∧ M.label i ∉ X ∧ M.count (M.label i) ≤ P.g (M.label i) := by
  obtain ⟨hit,mem⟩ := mem_filter.mp h
  have out := (mem_filter.mp mem).2.2
  simp only [barred,mem_insert,mem_union,not_or] at out
  exact ⟨hit,out.1,out.2.2,Nat.sub_eq_zero_iff_le.mp (ok.outside _ out.2.1)⟩

theorem many_eligible (ok : Within P M) (small : X.card < P.p) (a : G) :
    Fintype.card G ≤ 8*(eligible P M X a).card := by
  let T := barred P X a
  let V := cheapValues P X a
  have count : (∑ d ∈ V, M.count d) = (eligible P M X a).card :=
    sum_card_fiberwise_eq_card_filter M.S V M.label
  have le (d : G) (_ : d ∈ univ) :
      (if P.g d ≤ P.M then P.g d else 0) ≤
      P.g d-M.count d + (if d ∈ T then P.M else 0) + (if d ∈ V then M.count d else 0) := by
    by_cases heavy : P.g d ≤ P.M
    · by_cases bad : d ∈ T
      · rw [ite_eq_left bad,ite_eq_left heavy]; omega
      have inside : d ∈ V := mem_filter.mpr ⟨mem_univ _,heavy,bad⟩
      rw [ite_eq_left inside,ite_eq_left heavy]; omega
    rw [ite_eq_right heavy]; exact Nat.zero_le _
  have split := sum_le_sum le
  rw [sum_add_distrib,sum_add_distrib,deficits,sum_ite_mem,sum_ite_mem,univ_inter,
    univ_inter,sum_const,smul_eq_mul,count] at split
  have limit : T.card ≤ P.L + P.L/4 + 1 := by
    have := card_union_le P.Y X
    have := card_insert_le a (P.Y ∪ X)
    have := P.sparse
    unfold T barred
    unfold Scales.p at small
    omega
  have := Nat.mul_le_mul_right P.M limit
  have := P.light
  have := P.tradeRoom
  have hi := ok.high
  have err := ok.err
  unfold Scales.maxHoles at hi
  unfold Scales.maxError at err
  omega

def replacement (M : State G) (j a : G) := Function.update M.label j a

omit [Fintype G] in
theorem unchanged_at (out : j ∉ M.S) (a : G) (h : i ∈ M.S) : replacement M j a i = M.label i :=
  Function.update_of_ne (by rintro rfl; exact out h) _ _

omit [Fintype G] in
theorem index_valid (out : j ∉ M.S) (a : G) : (index M.S).Valid (replacement M j a) := by
  refine ⟨(M.valid M.S).left,?_⟩
  intro u hu v hv eq
  apply (M.valid M.S).right hu hv
  unfold Matching.dest at *
  rwa [unchanged_at out a hu,unchanged_at out a hv] at eq

theorem free_index (ok : Within P M) : ∃ j, j ∉ M.S := by
  have pos := P.positive.trans_le ok.low
  have : 0 < M.Sᶜ.card := by rw [card_compl]; exact pos
  obtain ⟨j,h⟩ := card_pos.mp this
  exact ⟨j,mem_compl.mp h⟩

omit [Fintype G] in
theorem changed_count {Q : Matching G G}
    (out : j ∉ M.S) (h : i ∈ M.S)
    (used : Q.used = insert j (M.S.erase i))
    (rep : Represents Q (replacement M j a) N) (d : G) :
    N.count d + (if M.label i=d then 1 else 0) =
    M.count d + (if a=d then 1 else 0) := by
  have eq : freq M.S (replacement M j a) d = M.count d := by
    unfold State.count freq
    apply congrArg Finset.card
    exact filter_congr fun v hv => by rw [unchanged_at out a hv]
  rw [rep.count,← eq,← unchanged_at out a h]
  have change := Retire.rotated h out used (replacement M j a) d
  rw [show replacement M j a j=a from Function.update_self _ _ _] at change
  exact change

theorem grow (ok : Within P M) (held : Held P M X) (fresh : freeCopy P M X a)
    (take : i ∈ eligible P M X a) (holes : N.holes = M.holes)
    (eq : ∀ d, N.count d + (if M.label i=d then 1 else 0) =
      M.count d + (if a=d then 1 else 0)) :
    Within P N ∧ Held P N (insert (M.label i) X) ∧
    (insert (M.label i) X).card = X.card+1 ∧ N.error P.g = M.error P.g := by
  obtain ⟨_,ne,out,low⟩ := eligible_mem ok take
  unfold freeCopy at fresh
  have mono (d : G) : N.gap P.g d = M.gap P.g d := by
    unfold State.gap
    have := eq d
    by_cases old : M.label i=d
    · subst d; rw [ite_eq_left rfl,ite_eq_right (Ne.symm ne)] at this; omega
    rw [ite_eq_right old] at this
    by_cases new : a=d
    · subst d; rw [ite_eq_left rfl] at this; omega
    rw [ite_eq_right new] at this
    omega
  refine ⟨ok.retain holes mono,?_,card_insert_of_notMem out,sum_congr rfl fun d _ => mono d⟩
  intro d
  have add : freq (insert (M.label i) X) id d =
      freq X id d + (if M.label i=d then 1 else 0) := by
    rw [freq,filter_insert]
    by_cases h : M.label i=d
    · rw [ite_eq_left h,ite_eq_left (show id (M.label i)=d from h),
        card_insert_of_notMem (fun m => out (mem_filter.mp m).1)]
      rfl
    rw [ite_eq_right h,ite_eq_right (show ¬id (M.label i)=d from h),add_zero]
    rfl
  rw [add]
  have h := eq d
  have le := held d
  by_cases old : M.label i=d
  · subst d
    rw [ite_eq_left rfl,ite_eq_right (Ne.symm ne)] at h
    rw [ite_eq_left rfl]
    omega
  rw [ite_eq_right old] at h ⊢
  by_cases new : a=d
  · subst d; rw [ite_eq_left rfl] at h; omega
  rw [ite_eq_right new] at h
  omega

end ModularGame.Template
