import ModularGame.Indexed
import ModularGame.Resources

/-!
# Appending independent labels

Work over the entire finite product of label choices. Exchanging a
single coordinate with an independent sample gives exact resampling
identities. All expectation bounds are in natural numbers, multiplied
through by the number of draws.
-/
open Finset
noncomputable section
namespace ModularGame.Append
open Mixing
variable {J α G : Type*} [DecidableEq J] [Fintype J]

def resample (i : J) (p : (J → α) × α) := (Function.update p.1 i p.2,p.1 i)

omit [Fintype J] in
theorem resample_twice (i : J) : Function.Involutive (resample (α:=α) i) := by
  rintro ⟨x,a⟩
  simp [resample]

theorem resample_sum [Fintype α] (i : J) (f : (J → α) → ℕ) :
    Fintype.card α * (∑ x, f x) = ∑ x, ∑ z, f (Function.update x i z) := by
  have e := Equiv.sum_comp (Equiv.ofBijective (resample (α:=α) i)
    (resample_twice i).bijective) (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simpa only [Equiv.ofBijective_apply,resample,sum_const,card_univ,smul_eq_mul,← mul_sum]
    using e.symm

variable [DecidableEq G] [AddCommGroup G]
  {D H : Finset G} {E : Finset (J × J)} {u : J → G} {B K : ℕ}

abbrev Draw (J : Type*) (D : Finset G) := J → ↥D

def endpoint (u : J → G) (x : Draw J D) (i : J) := u i + (x i).val

def load (f : J → G) (v : G) := (univ.filter (fun i => f i = v)).card

def collision (u : J → G) (x : Draw J D) :=
  ∑ i, ∑ j, if endpoint u x j = endpoint u x i then 1 else 0

def matchPair (u : J → G) (x : Draw J D) (i j : J) : ℕ :=
  if endpoint u x j = endpoint u x i then 1 else 0

theorem single_row (cap : ∀ v, load u v ≤ B) (x : Draw J D) (i : J) (z : ↥D) :
    ∑ j, matchPair u (Function.update x j z) i j ≤ 1+B := by
  let v := endpoint u x i - z.val
  have term (j : J) (_ : j ∈ univ) :
      matchPair u (Function.update x j z) i j ≤
        (if j=i then 1 else 0) + (if u j=v then 1 else 0) := by
    by_cases h : j=i
    · simp [matchPair,h]
    · have eq : u j+z.val = endpoint u x i ↔ u j=v := eq_sub_iff_add_eq.symm
      simp only [matchPair,endpoint,Function.update_self,Function.update_of_ne (Ne.symm h),
        ite_eq_right h,zero_add]
      exact le_of_eq (by simp only [← eq,endpoint])
  apply (sum_le_sum term).trans
  rw [sum_add_distrib,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id]
  have line := cap v
  unfold load at line
  rw [show univ.filter (fun j => j=i) = {i} by ext j; simp,card_singleton]
  exact Nat.add_le_add_left line 1

theorem collision_sum (pos : 0 < D.card) (cap : ∀ v, load u v ≤ B) :
    ∑ x : Draw J D, collision u x ≤
      Fintype.card (Draw J D) * (Fintype.card J * (1+B)) := by
  have one (i : J) (_ : i ∈ univ) :
      ∑ x : Draw J D, ∑ j, matchPair u x i j ≤
        Fintype.card (Draw J D) * (1+B) := by
    have d : 0 < Fintype.card ↥D := by simpa using pos
    apply Nat.le_of_mul_le_mul_left _ d
    rw [sum_comm,mul_sum]
    have line (j : J) : Fintype.card ↥D * (∑ x : Draw J D, matchPair u x i j) =
        ∑ x : Draw J D, ∑ z, matchPair u (Function.update x j z) i j :=
      resample_sum j (fun x => matchPair u x i j)
    simp only [line]
    rw [sum_comm]
    have row (x : Draw J D) (_ : x ∈ univ) :
        ∑ j, ∑ z, matchPair u (Function.update x j z) i j ≤ Fintype.card ↥D * (1+B) := by
      rw [sum_comm]
      simpa only [card_univ,smul_eq_mul] using
        sum_le_card_nsmul univ _ _ (fun z _ => single_row cap x i z)
    apply (sum_le_sum row).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact le_of_eq (by ring)
  unfold collision
  rw [sum_comm]
  apply (sum_le_sum one).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact le_of_eq (by ring)

def overlap0 (H : Finset G) (v : G) := if v=0 then 0 else overlap H v

def limit (H D : Finset G) (K : ℕ) :=
  ∀ v, ∑ z ∈ D, overlap0 H (v+z) ≤ K

def pairWeight (H : Finset G) (u : J → G) (x : Draw J D) (e : J × J) :=
  overlap0 H (endpoint u x e.1 - endpoint u x e.2)

def score (H : Finset G) (u : J → G) (E : Finset (J × J)) (x : Draw J D) :=
  ∑ e ∈ E, pairWeight H u x e

omit [DecidableEq J] [Fintype J] in
theorem translate_sum (H D : Finset G) (v : G) :
    ∑ z ∈ D, overlap0 H (v+z) =
      ∑ w ∈ (D.image (fun z => v+z)).erase 0, overlap H w := by
  rw [← sum_image (f:=overlap0 H) (add_right_injective v).injOn]
  unfold overlap0
  have e : (D.image (fun z => v+z)).erase 0 =
      (D.image (fun z => v+z)).filter (fun w => w ≠ 0) := by
    ext w
    simp [and_comm]
  rw [e,sum_filter]
  exact sum_congr rfl fun w _ => by by_cases h : w = 0 <;> simp [h]

omit [Fintype J] in
theorem one_pair (test : limit H D K) {e : J × J} (ne : e.1 ≠ e.2)
    (u : J → G) (x : Draw J D) :
    ∑ z, pairWeight H u (Function.update x e.1 z) e ≤ K := by
  let v := u e.1 - endpoint u x e.2
  have line (z : ↥D) : pairWeight H u (Function.update x e.1 z) e = overlap0 H (v+z.val) := by
    simp only [pairWeight,endpoint,Function.update_self,Function.update_of_ne ne.symm,v]
    congr 1
    abel
  simp only [line]
  apply le_trans _ (test v)
  rw [← sum_attach D]
  exact le_of_eq rfl

theorem score_sum (test : limit H D K) (ne : ∀ e ∈ E, e.1 ≠ e.2) (u : J → G) :
    D.card * (∑ x : Draw J D, score H u E x) ≤
      Fintype.card (Draw J D) * (E.card*K) := by
  have one (e : J × J) (he : e ∈ E) :
      D.card * (∑ x : Draw J D, pairWeight H u x e) ≤ Fintype.card (Draw J D)*K := by
    have d : Fintype.card ↥D = D.card := Fintype.card_coe _
    rw [← d,resample_sum e.1 (fun x => pairWeight H u x e)]
    simpa only [smul_eq_mul,card_univ] using
      sum_le_card_nsmul univ _ _ (fun x _ => one_pair test (ne e he) u x)
  unfold score
  rw [sum_comm,mul_sum]
  apply (sum_le_sum one).trans
  rw [sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

end ModularGame.Append
