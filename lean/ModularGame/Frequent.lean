import ModularGame.Gather
import ModularGame.Levels

/-!
# Choosing the frequent labels

Order the support by decreasing multiplicity. Choose the largest
prefix whose least frequent member pays the baseline amount. The
complement is controlled by a harmonic sum, including when no prefix
of size at least 2L meets this test.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Levels

variable {G I : Type*} [DecidableEq G] [Fintype G]
  {x : I → G} {U : Finset I} {w u L k : ℕ} {a b : G}

def key (x : I → G) (U : Finset I) (a : G) :=
  toLex (OrderDual.toDual (amount x U a), Fintype.equivFin G a)

def rank (x : I → G) (U : Finset I) := position (U.image x) (key x U)

def top (x : I → G) (U : Finset I) (k : ℕ) := initial (U.image x) (key x U) k

def pays (x : I → G) (U : Finset I) (u w k : ℕ) :=
  ∀ a ∈ top x U k, 2 * threshold u w k ≤ amount x U a

theorem key_inj (x : I → G) (U : Finset I) : Function.Injective (key x U) := by
  intro i j e
  exact (Fintype.equivFin G).injective (congrArg Prod.snd (toLex.injective e))

theorem top_card (x : I → G) (U : Finset I) (k : ℕ) :
    (top x U k).card = min k (U.image x).card :=
  initial_card _ (key_inj x U) k

theorem rank_order (ha : a ∈ U.image x) (le : rank x U b ≤ rank x U a) :
    amount x U a ≤ amount x U b := by
  by_contra! h
  have cmp : key x U a < key x U b :=
    Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  exact (position_strict ha cmp).not_ge le

theorem pick (x : I → G) (U : Finset I) (u w L : ℕ) :
    ∃ k, (k = 2*L ∨ (2*L ≤ k ∧ k ≤ (U.image x).card ∧ pays x U u w k)) ∧
      ∀ a ∈ U.image x, a ∉ top x U k →
        amount x U a ≤ 2 * threshold u w (rank x U a + 1) := by
  classical
  let P := U.image x
  let good := (range (P.card+1)).filter (fun k => 2*L ≤ k ∧ pays x U u w k)
  have tail (k : ℕ) (lo : 2*L ≤ k) (greatest : ∀ i ∈ good, i ≤ k)
      (a : G) (ha : a ∈ U.image x) (outside : a ∉ top x U k) :
      amount x U a ≤ 2 * threshold u w (rank x U a + 1) := by
    have low : k ≤ rank x U a :=
      le_of_not_gt (fun h => outside (mem_filter.mpr ⟨ha,h⟩))
    have high : rank x U a < P.card := position_lt ha _
    by_contra! freq
    have mem : rank x U a + 1 ∈ good := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩
      intro b hb
      exact freq.le.trans (rank_order ha (Nat.le_of_lt_succ (mem_filter.mp hb).2))
    have := greatest _ mem
    omega
  by_cases ne : good.Nonempty
  · let k := good.max' ne
    obtain ⟨mem,lo,high⟩ := mem_filter.mp (max'_mem good ne)
    have le : k ≤ P.card := Nat.le_of_lt_succ (mem_range.mp mem)
    exact ⟨k,Or.inr ⟨lo,le,high⟩,tail k lo (fun _ hi => le_max' good _ hi)⟩
  · exact ⟨2*L,Or.inl rfl,tail _ le_rfl (fun i hi => (ne ⟨i,hi⟩).elim)⟩

def outside (u w : ℕ) := 2*u + 16*budget u w*w

theorem tail_charge (u w k : ℕ) :
    ((2 * threshold u w (k+1):ℕ):ℝ) ≤ 2 + (8*(budget u w:ℝ))/(k+1) := by
  have e : (threshold u w (k+1):ℝ)*(k+1) ≤ 4*(budget u w:ℝ)+(k+1) := by
    exact_mod_cast ceil_upper (4*budget u w) (k+1)
  push_cast
  field_simp
  linarith

theorem outside_few (small : (U.image x).card ≤ u) (big : u ≤ 2^w) (wp : 0 < w)
    (tail : ∀ a ∈ U.image x, a ∉ top x U k →
      amount x U a ≤ 2 * threshold u w (rank x U a + 1)) :
    U.card ≤ (U.filter (fun i => x i ∈ top x U k)).card + outside u w := by
  classical
  let P := U.image x
  let E := P \ top x U k
  let f (i : ℕ) := (2:ℝ) + 8*(budget u w:ℝ)/(i+1)
  have mem : E ⊆ P := sdiff_subset
  have h (a : G) (ha : a ∈ E) : (amount x U a:ℝ) ≤ f (rank x U a) :=
    (Nat.cast_le.mpr (tail a (mem ha) (mem_sdiff.mp ha).2)).trans (tail_charge _ _ _)
  have charge : ∑ a ∈ E, (amount x U a:ℝ) ≤ ∑ i ∈ range P.card, f i := by
    apply (sum_le_sum h).trans
    apply le_trans (b:=∑ a ∈ P, f (rank x U a))
    · exact sum_le_sum_of_subset_of_nonneg mem (fun _ _ _ => by unfold f; positivity)
    · change (∑ a ∈ P, f (position P (key x U) a)) ≤ _
      rw [← sum_image (position_inj P (key_inj x U)),position_range P (key_inj x U)]
  have sum : ∑ i ∈ range P.card, f i =
      (P.card:ℝ)*2 + credit (8*budget u w) P.card := by
    unfold f credit
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    push_cast
    rfl
  have lim := credit_bound wp (small.trans big) (8*budget u w)
  have size : (P.card:ℝ) ≤ u := by exact_mod_cast small
  have le : (∑ a ∈ E, amount x U a) ≤ outside u w := by
    rw [sum] at charge
    have goal : ((∑ a ∈ E, amount x U a):ℝ) ≤ outside u w := by
      unfold outside
      push_cast at lim ⊢
      linarith
    exact_mod_cast goal
  unfold amount at le
  rw [sum_card_fiberwise_eq_card_filter] at le
  have eq : U.filter (fun i => x i ∈ E) = U.filter (fun i => x i ∉ top x U k) := by
    ext i
    have inP : i ∈ U → x i ∈ P := fun hi => mem_image_of_mem _ hi
    simp only [mem_filter,E,mem_sdiff]
    tauto
  rw [eq] at le
  have a := card_filter_add_card_filter_not (s:=U) (fun i => x i ∈ top x U k)
  omega

end ModularGame.Few
