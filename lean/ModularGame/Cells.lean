import ModularGame.Execution
import Mathlib.Tactic.Ring

/-!
# Small sumsets for arbitrary finite abelian groups

For an averaging parameter u choose a largest additively closed H with
u |H| ≤ n, then take just enough consecutive translates by one generator.
Minimality gives u |P| ≤ 2n. Pair and triple sums fit into at most three
translates of P. This proof isolates the combinatorial window property
from the implementation of a subgroup ordering.
-/
open Finset
noncomputable section
namespace ModularGame.Cells

variable {G : Type*} [DecidableEq G] [AddCommGroup G]
  {H : Finset G} {g a b : G} {j k u : ℕ}

def cell (H : Finset G) (g : G) (k : ℕ) :=
  (range k ×ˢ H).image (fun p => p.1 • g + p.2)

def Stable (H : Finset G) : Prop := 0 ∈ H ∧ ∀ a ∈ H, ∀ b ∈ H, a+b ∈ H

theorem mem_cell : a ∈ cell H g k ↔ ∃ i < k, ∃ t ∈ H, i • g + t = a := by
  constructor
  · intro h
    obtain ⟨⟨i,t⟩, hin, rfl⟩ := mem_image.mp h
    obtain ⟨hi, ht⟩ := mem_product.mp hin
    exact ⟨i,mem_range.mp hi,t,ht,rfl⟩
  · rintro ⟨i,hi,t,ht,rfl⟩
    exact mem_image.mpr ⟨(i,t), mem_product.mpr ⟨mem_range.mpr hi,ht⟩,rfl⟩

theorem cell_mono (h : j ≤ k) : cell H g j ⊆ cell H g k := by
  intro a ha
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_cell.mp ha
  exact mem_cell.mpr ⟨i, hi.trans_le h, t, ht, rfl⟩

theorem cell_add (stable : Stable H) (ha : a ∈ cell H g j) (hb : b ∈ cell H g k) :
    a + b ∈ cell H g (j+k) := by
  obtain ⟨p,hp,s,hs,rfl⟩ := mem_cell.mp ha
  obtain ⟨q,hq,t,ht,rfl⟩ := mem_cell.mp hb
  exact mem_cell.mpr ⟨p+q, by omega, s+t, stable.2 s hs t ht,
    by rw [add_smul]; abel⟩

theorem cell_subadd (H : Finset G) (g : G) (j k : ℕ) :
    (cell H g (j+k)).card ≤ (cell H g j).card + (cell H g k).card := by
  have sub : cell H g (j+k) ⊆ cell H g j ∪ (cell H g k).image (fun a => j • g + a) := by
    intro a ha
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_cell.mp ha
    by_cases small : i < j
    · exact mem_union_left _ (mem_cell.mpr ⟨i,small,t,ht,rfl⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨(i-j) • g+t,
        mem_cell.mpr ⟨i-j,by omega,t,ht,rfl⟩, ?_⟩)
      rw [← add_assoc, ← add_smul, Nat.add_sub_of_le (by omega)]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem cell_one (H : Finset G) (g : G) : cell H g 1 = H := by
  ext a
  simp [mem_cell]

variable [Fintype G]

private theorem large_cell (stable : Stable H) (outside : g ∉ H)
    (maximal : ∀ T : Finset G, Stable T → u*T.card ≤ Fintype.card G → T.card ≤ H.card) :
    ∃ k, Fintype.card G ≤ u*(cell H g k).card := by
  classical
  by_contra! no
  let T := univ.filter (fun a => ∃ k, a ∈ cell H g k)
  have incl (k : ℕ) : cell H g k ⊆ T := fun a ha =>
    mem_filter.mpr ⟨mem_univ _,k,ha⟩
  have sub : H ⊆ T := by simpa [cell_one] using incl 1
  have gin : g ∈ T := incl 2 (mem_cell.mpr ⟨1,by decide,0,stable.1,by simp⟩)
  have st : Stable T := by
    refine ⟨sub stable.1, ?_⟩
    intro a ha b hb
    obtain ⟨i,hi⟩ := (mem_filter.mp ha).2
    obtain ⟨j,hj⟩ := (mem_filter.mp hb).2
    exact incl _ (cell_add stable hi hj)
  have bounded : ∀ A ⊆ T, ∃ k, A ⊆ cell H g k := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨0,empty_subset _⟩
    | @insert a A _ ih =>
      intro inside
      obtain ⟨i, hi⟩ := (mem_filter.mp (inside (mem_insert_self _ _))).2
      obtain ⟨j, hj⟩ := ih ((subset_insert _ _).trans inside)
      exact ⟨max i j, insert_subset (cell_mono (le_max_left _ _) hi)
        (hj.trans (cell_mono (le_max_right _ _)))⟩
  obtain ⟨k, hk⟩ := bounded T Subset.rfl
  have le := maximal T st
    ((Nat.mul_le_mul_left _ (card_le_card hk)).trans (no k).le)
  exact outside (eq_of_subset_of_card_le sub le ▸ gin)

/-- One support set for both pair sums and triple sums. -/
theorem small_sumset (pos : 0 < u) (size : u ≤ Fintype.card G) :
    ∃ P R : Finset G, Fintype.card G ≤ u*P.card ∧ u*P.card ≤ 2*Fintype.card G ∧
      R.card ≤ 3*P.card ∧
      (∀ a ∈ P, ∀ b ∈ P, a+b ∈ R) ∧ (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a+b+c ∈ R) := by
  classical
  let U := (univ : Finset G).powerset.filter (fun H => Stable H ∧ u*H.card ≤ Fintype.card G)
  have base : ({0} : Finset G) ∈ U := by simp [U,Stable,size]
  obtain ⟨H, hh, max⟩ := exists_max_image U Finset.card ⟨_,base⟩
  obtain ⟨stable, low⟩ := (mem_filter.mp hh).2
  have enough : ∃ (g : G) (k : ℕ), Fintype.card G ≤ u*(cell H g k).card := by
    by_cases full : H = univ
    · exact ⟨0,1,by rw [cell_one,full,card_univ]; exact Nat.le_mul_of_pos_left _ pos⟩
    obtain ⟨g,hg⟩ := not_forall.mp (show ¬ ∀ g, g ∈ H from
      fun h => full (eq_univ_of_forall h))
    exact ⟨g, large_cell (u := u) stable hg
      (fun T hs ht => max T (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,ht⟩))⟩
  obtain ⟨g,ex⟩ := enough
  let k := Nat.find ex
  have large : Fintype.card G ≤ u*(cell H g k).card := Nat.find_spec ex
  have pk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at large
    simp [cell] at large
  have sm : u*(cell H g (k-1)).card < Fintype.card G :=
    lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  have sub := cell_subadd H g (k-1) 1
  rw [Nat.sub_add_cancel pk, cell_one] at sub
  have small := Nat.mul_le_mul_left u sub
  rw [Nat.mul_add] at small
  refine ⟨cell H g k, cell H g (k+k+k), large, by omega, ?_, ?_, ?_⟩
  · have := cell_subadd H g k k
    have := cell_subadd H g (k+k) k
    omega
  · exact fun _ ha _ hb => cell_mono (by omega) (cell_add stable ha hb)
  · exact fun _ ha _ hb _ hc => cell_add stable (cell_add stable ha hb) hc

variable {I : Type*}

theorem shift_total (S : Finset I) (x : I → G) (P : Finset G) :
    ∑ t : G, (S.filter (fun i => x i - t ∈ P)).card = S.card * P.card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro i _
  have shift := Equiv.sum_comp (Equiv.subLeft (x i)) (fun v => if v ∈ P then (1:ℕ) else 0)
  simpa using shift

theorem shift_choose {m : ℕ} (S : Finset I) (x : I → G) (P : Finset G)
    (cnt : S.card = m) (lower : Fintype.card G ≤ (m/k)*P.card) :
    ∃ C ⊆ S, C.card = k ∧ ∃ t, ∀ i ∈ C, x i-t ∈ P := by
  have ht : ∑ _t : G, k ≤ ∑ t : G, (S.filter (fun i => x i - t ∈ P)).card := by
    rw [shift_total, sum_const, smul_eq_mul, card_univ, cnt]
    calc
      _ ≤ ((m/k)*P.card)*k := Nat.mul_le_mul_right _ lower
      _ = ((m/k)*k)*P.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self m k)
  obtain ⟨t, _, le⟩ := exists_le_of_sum_le univ_nonempty ht
  obtain ⟨C, sub, cc⟩ := exists_subset_card_eq le
  exact ⟨C, sub.trans (filter_subset _ _), cc, t, fun i hi => (mem_filter.mp (sub hi)).2⟩

/-- Two translated copies of a common cell suffice for the short-sum
requirements. The index set can have repeated labels. -/
theorem choose {m : ℕ} (Y : Finset I) (H : Finset G) (x : I → G)
    (cy : Y.card = m) (ch : H.card = m) (pk : 0 < k) (km : k ≤ m) :
    ∃ C ⊆ Y, ∃ S ⊆ H, C.card = k ∧ S.card = k ∧ ∃ Q R : Finset G,
      m*Q.card ≤ 12*Fintype.card G*k ∧ m*R.card ≤ 12*Fintype.card G*k ∧
      (∀ s ∈ S, ∀ t ∈ S, s+t ∈ Q) ∧ (∀ i ∈ C, ∀ s ∈ S, ∀ t ∈ S, x i+s+t ∈ R) := by
  let u := m/k
  have pu : 0 < u := Nat.div_pos km pk
  have un : u ≤ Fintype.card G :=
    (Nat.div_le_self _ _).trans (ch.ge.trans (card_le_univ _))
  obtain ⟨P, W, lower, upper, size, pair, triple⟩ := small_sumset pu un
  obtain ⟨C,hc,cc,a,left⟩ := shift_choose Y x P cy lower
  obtain ⟨S,hs,cs,b,right⟩ := shift_choose H id P ch lower
  have ab : m < (u+1)*k := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (m/k)) pk
  have small : m ≤ 2*u*k := ab.le.trans (Nat.mul_le_mul_right _ (by omega))
  have bound (z : G) : m*(W.image (fun w => z+w)).card ≤ 12*Fintype.card G*k := by
    calc
      _ ≤ (2*u*k)*(3*P.card) := Nat.mul_le_mul small (card_image_le.trans size)
      _ = 6 * (u*P.card) * k := by ring
      _ ≤ 6 * (2*Fintype.card G) * k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
      _ = _ := by ring
  refine ⟨C,hc,S,hs,cc,cs,_,_,bound (b+b),bound (a+b+b),?_,?_⟩
  · intro s hs t ht
    exact mem_image.mpr ⟨_, pair _ (right s hs) _ (right t ht), by simp only [id_eq]; abel⟩
  · intro i hi s hs t ht
    exact mem_image.mpr ⟨_, triple _ (left i hi) _ (right s hs) _ (right t ht),
      by simp only [id_eq]; abel⟩

end ModularGame.Cells
