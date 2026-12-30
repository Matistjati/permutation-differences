import ModularGame.Blend.Pivot.Level
import ModularGame.Blend.Merge

/-!
# Applying the tableau to an actual dyadic level

Columns are displacement differences. Every entry is zero, one or
minus one before grouping by intervals. Hence the number of sources
is a valid bound for every entry passed to a tableau.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot
variable {G K : Type*} [Fintype G] [Fintype K] [DecidableEq K]
  {π : Equiv.Perm G} {L : Line π} {u : G → ℚ} {w k t : ℕ} {Q R : ℤ}

omit [Fintype K] [DecidableEq K] in
theorem interval {F : G → K → ℚ} (raw : ∀ i, Integer 1 (F i)) (C : Finset G) :
    Integer (Fintype.card G) (∑ i ∈ C, F i) := by
  intro a
  choose z eq size using fun i => raw i a
  refine ⟨∑ i ∈ C, z i,?_,?_⟩
  · simp only [Int.cast_sum,Finset.sum_apply,eq]
  have mag (i : G) : |z i| ≤ (1:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast size i
  have cmp : |∑ i ∈ C, z i| ≤ (Fintype.card G:ℤ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=C) (fun i _ => mag i)).trans
      (by simpa using (Int.ofNat_le.mpr (card_le_univ C))))
  rw [← Int.natCast_natAbs] at cmp
  exact_mod_cast cmp

omit [DecidableEq K] [Fintype K] [Fintype G] in
theorem ternary [AddCommGroup G] [DecidableEq G] (S : Finset G)
    (A B : Equiv.Perm G) (i : G) : Integer 1 (Blend.columns S A B i) := by
  intro c
  unfold Blend.columns wt
  split_ifs
  · exact ⟨0,by norm_num,by decide⟩
  · exact ⟨1,by norm_num,by decide⟩
  · exact ⟨-1,by norm_num,by decide⟩
  exact ⟨0,by norm_num,by decide⟩

def Change (L : Line π) (F : G → K → ℚ) (k : ℕ) (u v : G → ℚ) :=
  ∃ (a b : ℕ → ℚ),
    Block (Fintype.card G) (L.active k u) (fun j => ∑ i ∈ L.chunk k j, F i) a b ∧
    (∀ i, u i = a (L.part k i)) ∧
    ∀ i, v i = if L.part k i ∈ L.active k u then b (L.part k i) else u i

theorem level (flat : L.Flat k u) (box : ∀ i, InBox (u i)) (F : G → K → ℚ)
    (raw : ∀ i, Integer 1 (F i)) (pos : 0 < Fintype.card G)
    (dim : Fintype.card K ≤ 2*Fintype.card G) (word : 2*Fintype.card G ≤ 2^w)
    (old : Fits (Fintype.card K) w t Q) (baseDen : ∀ i, Over Q (u i)) :
    ∃ v R, Change L F k u v ∧ Fits (Fintype.card K) w (t+1) R ∧ (∀ i, Over R (v i)) ∧
      (∀ i, InBox (v i)) ∧ L.Flat k v ∧
      (∀ i, L.part k i ∉ L.active k u → v i = u i) ∧
      (∑ i, v i • F i) = ∑ i, u i • F i ∧
      (L.active k v).card ≤ Fintype.card K := by
  let A := L.active k u
  have lift : ∀ j, ∃ t, ∀ i, L.part k i = j → u i = t := by
    intro j
    by_cases h : ∃ i, L.part k i = j
    · obtain ⟨i, rfl⟩ := h
      exact ⟨u i, fun k e => flat k i e⟩
    exact ⟨0,fun i e => (h ⟨i,e⟩).elim⟩
  choose a ha using lift
  have box' (j : ℕ) (hj : j ∈ A) : InBox (a j) := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    rw [← ha _ i rfl]
    exact box i
  have carry (j : ℕ) (hj : j ∈ A) : Over Q (a j) := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    rw [← ha _ i rfl]
    exact baseDen i
  obtain ⟨b,R,run,next,div,bounded⟩ := block A (fun j => ∑ i ∈ L.chunk k j, F i)
    a (fun j _ => interval raw _) pos dim word old box' carry
  obtain ⟨hb,same,few⟩ := run.sound
  let v (i : G) := if L.part k i ∈ A then b (L.part k i) else u i
  have fix (i : G) (h : L.part k i ∉ A) : v i = u i := ite_eq_right h
  have new (j : ℕ) (hj : j ∈ A) (i : G) (e : L.part k i = j) : v i = b j := by
    simp [v, e, hj]
  refine ⟨v,R,⟨a,b,run,fun i => ha _ i rfl,fun _ => rfl⟩,next,?_,?_,?_,fix,?_,?_⟩
  · intro i
    by_cases h : L.part k i ∈ A
    · rw [new _ h _ rfl]
      exact bounded _ h
    rw [fix _ h]
    obtain ⟨D,rfl⟩ := div
    exact (baseDen i).mul D
  · intro i
    by_cases h : L.part k i ∈ A
    · rw [new _ h _ rfl]
      exact hb _ h
    · rw [fix _ h]
      exact box i
  · intro i k e
    unfold v
    rw [flat i k e, e]
  · have ea := L.weighted k F A u a (fun j _ => ha j)
    have eb := L.weighted k F A v b new
    rw [ea, eb] at same
    have rest : (∑ i ∈ univ.filter (fun i => L.part k i ∉ A), v i • F i) =
        ∑ i ∈ univ.filter (fun i => L.part k i ∉ A), u i • F i := by
      exact sum_congr rfl fun i hi => by rw [fix _ (mem_filter.mp hi).2]
    rw [← sum_filter_add_sum_filter_not univ (fun i => L.part k i ∈ A) (fun i => v i • F i),
      ← sum_filter_add_sum_filter_not univ (fun i => L.part k i ∈ A) (fun i => u i • F i),
      same, rest]
  · refine (card_le_card ?_).trans few
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hv := (mem_filter.mp hi).2
    have mem : L.part k i ∈ A := by
      by_contra hn
      rw [fix _ hn] at hv
      exact hn ((flat.active_iff i).mpr hv)
    exact mem_filter.mpr ⟨mem, by rwa [new _ mem _ rfl] at hv⟩

end ModularGame.Blend.Pivot
