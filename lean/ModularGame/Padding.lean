import ModularGame.Relabel

/-!
# Distributing temporary copies

It suffices to fill any B places under upper quotas. Rounding each
proportional quota up guarantees enough places, while the frequency
condition absorbs the rounding error. This gives the quantitative
bound required by the correction argument.
-/
open Finset
noncomputable section
namespace ModularGame.Retire
open Few

variable {G I : Type*} [DecidableEq G] [Fintype G]
  {x : I → G} {U : Finset I} {D F : Finset G} {B n s : ℕ}

theorem assign_quotas (q : G → ℕ) (enough : B ≤ ∑ d, q d) :
    ∃ p : Fin B → G, ∀ d, amount p univ d ≤ q d := by
  let T := Σ d : G, Fin (q d)
  have size : Fintype.card (Fin B) ≤ Fintype.card T := by
    simpa only [T,Fintype.card_fin,Fintype.card_sigma] using enough
  let e : Fin B ↪ T := (Function.Embedding.nonempty_of_card_le size).some
  let p (i : Fin B) := (e i).1
  let index (v : T) := (v.1,v.2.val)
  have inj : Function.Injective index := by
    rintro ⟨d,k⟩ ⟨a,l⟩ eq
    have same : d = a := (Prod.mk.inj eq).1
    subst a
    have z : k.val = l.val := (Prod.mk.inj eq).2
    rw [Fin.ext z]
  refine ⟨p,?_⟩
  intro d
  rw [← card_range (q d)]
  apply card_le_card_of_injOn (fun i => (e i).2.val)
  · intro i hi
    have h : p i = d := (mem_filter.mp hi).2
    rw [← h]
    exact mem_range.mpr (e i).2.isLt
  · intro i hi j hj eq
    exact e.injective (inj (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq))

def quota (x : I → G) (U : Finset I) (F : Finset G) (B n : ℕ) (d : G) :=
  if d ∈ F then (3*B*amount x U d) ⌈/⌉ n else 0

def Padded (x : I → G) (U : Finset I) (F : Finset G) (p : Fin B → G) (n s : ℕ) :=
  (∀ i, p i ∈ F) ∧ ∀ d, n*amount p univ d ≤ (3*B+2*s)*amount x U d

theorem distribute (np : 0 < n) (many : n ≤ 3 * ∑ d ∈ F, amount x U d)
    (heavy : ∀ d ∈ F, n ≤ 2*s*amount x U d) (B : ℕ) :
    ∃ p : Fin B → G, Padded x U F p n s := by
  let q := quota x U F B n
  have enough : B ≤ ∑ d, q d := by
    apply Nat.le_of_mul_le_mul_right _ np
    apply le_trans _ (Nat.mul_le_mul_right _ (sum_le_sum_of_subset (f:=q) (subset_univ F)))
    have e := sum_le_sum (s:=F) (fun d hd => show 3*B*amount x U d ≤ q d*n by
      rw [show q d = _ from ite_eq_left hd]
      exact ceil_lower np _)
    rw [← mul_sum,← sum_mul] at e
    have a := Nat.mul_le_mul_left B many
    linarith
  obtain ⟨p,le⟩ := assign_quotas q enough
  refine ⟨p,?_,?_⟩
  · intro i
    by_contra miss
    have pos : 0 < amount p univ (p i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have lt := pos.trans_le (le _)
    simp [q,quota,miss] at lt
  · intro d
    apply (Nat.mul_le_mul_left _ (le _)).trans
    unfold q quota
    split
    next hd =>
      have a := ceil_upper (3*B*amount x U d) n
      have b := heavy d hd
      linarith
    next => simp

def frequent (x : I → G) (U : Finset I) (D : Finset G) (n s : ℕ) :=
  D.filter (fun d => n ≤ 2*s*amount x U d)

omit [Fintype G] in
theorem frequent_mass (sp : 0 < s) (few : D.card ≤ s)
    (density : 5*n ≤ 6 * ∑ d ∈ D, amount x U d) :
    n ≤ 3 * ∑ d ∈ frequent x U D n s, amount x U d := by
  let F := frequent x U D n s
  have sub : F ⊆ D := filter_subset _ _
  have small (d : G) (hd : d ∈ D \ F) : 2*s*amount x U d ≤ n := by
    obtain ⟨mem,no⟩ := mem_sdiff.mp hd
    exact (lt_of_not_ge (fun e => no (mem_filter.mpr ⟨mem,e⟩))).le
  have total := sum_le_card_nsmul _ _ _ small
  rw [← mul_sum,smul_eq_mul] at total
  have count := (card_le_card (show D \ F ⊆ D from sdiff_subset)).trans few
  have le : 2 * ∑ d ∈ D \ F, amount x U d ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ sp
    have cap := total.trans (Nat.mul_le_mul_right n count)
    linarith
  have split := sum_sdiff sub (f:=amount x U)
  change n ≤ 3 * ∑ d ∈ F, amount x U d
  omega

theorem padding (np : 0 < n) (sp : 0 < s) (few : D.card ≤ s)
    (density : 5*n ≤ 6 * ∑ d ∈ D, amount x U d) (B : ℕ) :
    ∃ p : Fin B → G, Padded x U D p n s := by
  obtain ⟨p,mem,high⟩ := distribute np (frequent_mass sp few density)
    (fun d hd => (mem_filter.mp hd).2) B
  exact ⟨p,fun i => (mem_filter.mp (mem i)).1,high⟩

end ModularGame.Retire
