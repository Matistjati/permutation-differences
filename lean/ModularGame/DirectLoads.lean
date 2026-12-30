import ModularGame.TwoResources

/-!
# The direct endpoint sums and their peak bound

The candidates are all pairs of a starting hole and a new label.
Their loads as endpoints are bounded by the translated uniform
kernel test after random flips of the given partial matching.
-/
open Finset
noncomputable section
namespace ModularGame.Direct
open ModularGame.Append Endpoints Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G]
  {D H : Finset G} {r K A : ℕ} {M : Matching I G} {x : I → G}

abbrev Pairs (H D : Finset G) := ↥H × ↥D

def start (p : Pairs H D) := p.1.val

def label (p : Pairs H D) := p.2.val

def finish (p : Pairs H D) := start p + label p

omit [AddCommGroup G] in
theorem start_cap (H D : Finset G) (v : G) : load (start (H:=H) (D:=D)) v ≤ D.card := by
  apply card_le_card_of_injOn label
  · exact fun p _ => p.2.property
  · intro p hp q hq eq
    exact Prod.ext (Subtype.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
      (Subtype.ext eq)

omit [AddCommGroup G] in
theorem label_cap (H D : Finset G) (v : G) : load (label (H:=H) (D:=D)) v ≤ H.card := by
  apply card_le_card_of_injOn start
  · exact fun p _ => p.1.property
  · intro p hp q hq eq
    exact Prod.ext (Subtype.ext eq)
      (Subtype.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))

theorem finish_cap (H D : Finset G) (v : G) :
    load (finish (H:=H) (D:=D)) v ≤ (H.filter (fun t => v-t ∈ D)).card := by
  apply card_le_card_of_injOn start
  · intro p hp
    have e : start p + label p = v := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨p.1.property,?_⟩
    rw [← e,add_sub_cancel_left]
    exact p.2.property
  · intro p hp q hq eq
    have sum : start p + label p = start q + label q :=
      (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    rw [eq] at sum
    exact Prod.ext (Subtype.ext eq) (Subtype.ext (add_left_cancel sum))

def Low (H D : Finset G) (K : ℕ) := ∀ v, load (finish (H:=H) (D:=D)) v ≤ K

open scoped Classical in
def high (H D : Finset G) (K : ℕ) : ℝ := if Low H D K then 0 else 1

variable [Fintype G]

theorem union (M : Matching I G) (dp : 0 < D.card) (K : ℕ) :
    high M.holes D K ≤ ∑ v, Flow.flag K ((D.card,Flow.uniform D),v) M := by
  have nn (v : G) (_ : v ∈ univ) : 0 ≤ Flow.flag K ((D.card,Flow.uniform D),v) M := by
    unfold Flow.flag excess
    split <;> norm_num
  unfold high
  split
  next => exact sum_nonneg nn
  next bad =>
    unfold Low at bad
    push Not at bad
    obtain ⟨v,hv⟩ := bad
    have size := hv.le.trans (finish_cap _ _ v)
    have e : Flow.flag K ((D.card,Flow.uniform D),v) M = 1 := by
      unfold Flow.flag excess
      apply ite_eq_left
      have eq := Flow.uniform_supply M.holes dp 1 v
      rw [one_mul,one_mul] at eq
      change (K:ℝ) ≤ Flow.supply M.holes D.card (Flow.uniform D) v
      rw [eq]
      exact_mod_cast size
    exact (le_of_eq e.symm).trans (single_le_sum nn (mem_univ v))

theorem high_tail (ok : M.Valid x) (pos : 0 < M.holes.card)
    (dp : 0 < D.card) (K steps : ℕ) :
    forecast x (fun N => high N.holes D K) steps M ≤
      Fintype.card G * Flow.errorRate (Fintype.card G) M.holes.card steps D.card K := by
  have bound (v : G) (_ : v ∈ univ) :
      forecast x (Flow.flag K ((D.card,Flow.uniform D),v)) steps M ≤
        Flow.errorRate (Fintype.card G) M.holes.card steps D.card K :=
    Flow.flag_bound ok pos _ (Flow.uniform_kernel dp) le_rfl _ _
  apply (forecast_mono x (fun N => union N dp K) M steps).trans
  rw [forecast_sum]
  simpa only [nsmul_eq_mul,card_univ] using sum_le_card_nsmul _ _ _ bound

theorem choose_pairs (two : 2 ≤ H.card) (dp : 0 < D.card)
    (small : Low H D K)
    (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ A)
    (rp : 0 < r) (rate : Enough (Fintype.card G) H.card (max D.card H.card) A r) :
    ∃ (h : G) (W : Finset (Pairs H D)), Selected H finish start (repeats label) h W ∧
      Set.InjOn label (↑W : Set (Pairs H D)) ∧
      H.card * (H.card * D.card) ≤ 1536 * Fintype.card G * K * (1+4*r) * W.card := by
  have : Nonempty ↥D := nonempty_coe_sort.mpr (card_pos.mp dp)
  have : Nonempty ↥H := nonempty_coe_sort.mpr (card_pos.mp (by omega))
  obtain ⟨h,W,sel,inj,sz⟩ := selection two (fun i => i.1.property) small
    (fun v => (start_cap H D v).trans (le_max_left _ _))
    (fun v => (label_cap H D v).trans (le_max_right _ _)) flat rp rate
  refine ⟨h,W,sel,inj,?_⟩
  simpa only [Pairs,Fintype.card_prod,Fintype.card_coe] using sz

end ModularGame.Direct
