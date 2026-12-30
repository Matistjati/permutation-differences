import ModularGame.Shuffle
import ModularGame.MarkPacking

/-!
# Probability of a good first segment in a uniform greedy order

The width is an analysis parameter. For every greedy order that
starts with the indicated segment, the full scan retains its gains.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Endpoints

variable {G : Type*} [DecidableEq G] {A P T : Finset G} {C : Finset (G×G)}

def initialSet (A : Finset G) (C : Finset (G×G)) :=
  if pos : 0 < A.card then
    (exists_subset_card_eq (show takeSize A C ≤ A.card from width_le pos _)).choose
  else ∅

theorem initial_size (pos : 0 < A.card) (C : Finset (G×G)) :
    initialSet A C ∈ A.powersetCard (takeSize A C) := by
  rw [initialSet,dite_eq_left pos]
  exact mem_powersetCard.mpr (exists_subset_card_eq
    (show takeSize A C ≤ A.card from width_le pos _)).choose_spec

def firstSet (A : Finset G) (C : Finset (G×G)) (σ : Equiv.Perm ↥A) :=
  shuffle σ (initialSet A C)

theorem order_good (pos : 0 < A.card) (C : Finset (G×G)) :
    3/4 ≤ avg (fun σ => flag (firstSet A C σ ∈ goodPrefixes A C)) := by
  let W := A.powersetCard (takeSize A C)
  let U := goodPrefixes A C
  have sub : U ⊆ W := filter_subset _ _
  have wp : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,initial_size pos C⟩)
  have size : ∑ P ∈ W, flag (P ∈ U) = U.card := by
    have eq (P : Finset G) : flag (P ∈ U) = (if P ∈ U then 1 else 0 : ℝ) := by
      by_cases h : P ∈ U <;> simp [h,flag]
    have all : W.filter (fun P => P ∈ U) = U := by
      ext P
      exact mem_filter.trans (and_iff_right_of_imp fun h => sub h)
    rw [sum_congr rfl (fun P _ => eq P),← sum_filter,all,sum_const,nsmul_eq_mul,mul_one]
  unfold firstSet
  rw [uniform_prefix (initial_size pos C) (fun P => flag (P ∈ U)),
    size,le_div_iff₀ wp]
  have count : (3:ℝ)*W.card ≤ 4*U.card := by exact_mod_cast prefix_probability A C pos
  linarith only [count]

def After (A : Finset G) (C : Finset (G×G)) (P T : Finset G) :=
  Scan C A T ∧ ∃ S ⊆ T, Scan C P S

theorem after_exists (C : Finset (G×G)) (sub : P ⊆ A) :
    ∃ T, After A C P T := by
  obtain ⟨S,run⟩ := scan_exists C P
  obtain ⟨T,keep,all⟩ := run.more A
  rw [union_eq_left.mpr sub] at all
  exact ⟨T,all,S,keep,run⟩

variable [AddCommGroup G] [Fintype G] {E H : Finset G} {L : G → Finset G}
  {k : G} {r : ℕ}

def CleanOrder (E H : Finset G) (L : G → Finset G) (C : Finset (G×G)) (r : ℕ)
    (k : G) (σ : Equiv.Perm ↥(Marks.remain E H L k)) :=
  k ∈ Marks.good E H L C r ∧
  firstSet _ (Marks.graph E H L C k) σ ∈
    goodPrefixes (Marks.remain E H L k) (Marks.graph E H L C k)

theorem clean_scan (ep : 0 < E.card) (hp : 0 < H.card) (mirror : Mirror C)
    {σ : Equiv.Perm ↥(Marks.remain E H L k)} (clean : CleanOrder E H L C r k σ)
    (run : After (Marks.remain E H L k) (Marks.graph E H L C k)
      (firstSet _ (Marks.graph E H L C k) σ) T) :
    Marks.Result E H L C r k T := by
  obtain ⟨all,S,keep,before⟩ := run
  obtain ⟨sub,holes,inj,clear,safe⟩ := Marks.safe all mirror
  exact ⟨all,sub,holes,inj,clear,safe,(Marks.packed_size ep hp clean.1 clean.2 before).trans
    (Nat.mul_le_mul_left _ (card_le_card keep))⟩

theorem clean_exists {σ : Equiv.Perm ↥(Marks.remain E H L k)}
    (clean : CleanOrder E H L C r k σ) :
    ∃ T, After (Marks.remain E H L k) (Marks.graph E H L C k)
      (firstSet _ (Marks.graph E H L C k) σ) T :=
  after_exists _ (mem_powersetCard.mp (mem_filter.mp clean.2).1).1

def orderRate (E H : Finset G) (L : G → Finset G) (C : Finset (G×G)) (r : ℕ) (k : G) :=
  avg (fun σ => flag (CleanOrder E H L C r k σ))

theorem order_rate (ep : 0 < E.card) (hp : 0 < H.card)
    (hit : k ∈ Marks.good E H L C r) : 3/4 ≤ orderRate E H L C r k := by
  simp only [orderRate,CleanOrder,hit,true_and]
  exact order_good (Marks.positive ep hp hit) _

def packRate (E H : Finset G) (L : G → Finset G) (C : Finset (G×G)) (r : ℕ) :=
  (∑ q ∈ E ×ˢ H, orderRate E H L C r (q.1+q.2))/(E.card*H.card:ℝ)

theorem pack_rate (ep : 0 < E.card) (hp : 0 < H.card)
    (many : E.card*H.card ≤
      2*((E ×ˢ H).filter (fun q => q.1 + q.2 ∈ Marks.good E H L C r)).card) :
    3/8 ≤ packRate E H L C r := by
  let S := (E ×ˢ H).filter (fun q => q.1 + q.2 ∈ Marks.good E H L C r)
  have line (q : G × G) (hq : q ∈ S) : 3/4 ≤ orderRate E H L C r (q.1+q.2) :=
    order_rate ep hp (mem_filter.mp hq).2
  have bound := sum_le_sum line
  rw [sum_const,nsmul_eq_mul] at bound
  rw [packRate,le_div_iff₀ (by positivity)]
  have count : (E.card:ℝ)*H.card ≤ 2*S.card := by exact_mod_cast many
  have sub : S ⊆ E ×ˢ H := filter_subset _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · linarith only [bound,count]
  · intro q _ _
    exact div_nonneg (sum_nonneg fun _ _ => flag_nn _) (by positivity)

end ModularGame.Samples
