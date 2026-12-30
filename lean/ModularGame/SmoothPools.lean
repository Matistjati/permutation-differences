import ModularGame.GeneratorSmoothing
import ModularGame.OwnerEnergy
import ModularGame.Gather
import ModularGame.Energy

/-!
# Sampling from generator lists and a sparse pool

One half of the label distribution is uniform on the entries of
the intact lists. The other half is uniform on a pool with small
differences. Any set of sufficiently high probability captures a
large part of the pool and an entire generating list.
-/
open Finset
noncomputable section
namespace ModularGame.Smooth

variable {G I : Type*} [Fintype G] [DecidableEq G] {x : I → G} {E : Finset I}
    {V D : Finset G} {d Δ M w T : ℕ}

def law (x : I → G) (E : Finset I) (g : G) := (freq E x g:ℝ)/E.card

def mixture (x : I → G) (E : Finset I) (V : Finset G) (g : G) :=
  (law x E g + law id V g)/2

theorem law_mass (x : I → G) (ep : 0 < E.card) : ∑ g, law x E g = 1 := by
  unfold law
  rw [← sum_div,← Nat.cast_sum,freq_sum,div_self (by positivity)]

omit [Fintype G] in
theorem law_set (x : I → G) (E : Finset I) (D : Finset G) :
    ∑ g ∈ D, law x E g = ((E.filter (fun i => x i ∈ D)).card:ℝ) / E.card := by
  unfold law freq
  rw [← sum_div,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]

omit [Fintype G] in
theorem law_nn (x : I → G) (E : Finset I) (g : G) : 0 ≤ law x E g := by
  unfold law
  positivity

theorem law_kernel (x : I → G) (ep : 0 < E.card) : Flow.Kernel 1 (law x E) := by
  refine ⟨by decide,law_nn _ _,law_mass x ep,fun g => ?_⟩
  rw [Nat.cast_one,one_mul,← law_mass x ep]
  exact single_le_sum (fun h _ => law_nn x E h) (mem_univ g)

theorem mixture_kernel (x : I → G) (ep : 0 < E.card) (vp : 0 < V.card) :
    Flow.Kernel 1 (mixture x E V) := by
  have nn (g : G) : 0 ≤ mixture x E V g :=
    div_nonneg (add_nonneg (law_nn _ _ _) (law_nn _ _ _)) (by norm_num)
  have mass : ∑ g, mixture x E V g = 1 := by
    unfold mixture
    rw [← sum_div,sum_add_distrib,law_mass x ep,law_mass id vp]
    norm_num
  refine ⟨by decide,nn,mass,fun g => ?_⟩
  rw [Nat.cast_one,one_mul,← mass]
  exact single_le_sum (fun h _ => nn h) (mem_univ g)

theorem mixture_survives (ep : 0 < E.card) (vp : 0 < V.card)
    (miss : 16*(w:ℝ)*(∑ g ∈ Dᶜ, mixture x E V g) ≤ 1) :
    8*w*(E.filter (fun i => x i ∈ Dᶜ)).card ≤ E.card ∧
    8*w*(V \ D).card ≤ V.card := by
  have h : 8*(w:ℝ)*((∑ g ∈ Dᶜ, law x E g) + (∑ g ∈ Dᶜ, law id V g)) ≤ 1 := by
    unfold mixture at miss
    rw [← sum_div,sum_add_distrib] at miss
    linarith
  rw [law_set,law_set,show V.filter (fun i => id i ∈ Dᶜ) = V \ D by ext; simp] at h
  have a : 8*(w:ℝ)*(((E.filter (fun i => x i ∈ Dᶜ)).card:ℝ)/E.card) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)).trans h
  have b : 8*(w:ℝ)*(((V \ D).card:ℝ)/V.card) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)).trans h
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at a b
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

variable [AddCommGroup G]

theorem pool_pairs (sub : D ⊆ V) (sparse : Many.Sparse V Δ) :
    D.card^2 ≤ D.card + (Flow.ball D 1).card*Δ := by
  have line (g : G) (_ : g ∈ univ) :
      Mixing.overlap D g ≤
        (if g = 0 then D.card else 0) + (if g ∈ Flow.ball D 1 then Δ else 0) := by
    by_cases zero : g = 0
    · exact (card_le_card inter_subset_left).trans
        ((ite_eq_left zero).symm.le.trans (Nat.le_add_right _ _))
    by_cases mem : g ∈ Flow.ball D 1
    · rw [ite_eq_right zero,zero_add,ite_eq_left mem]
      exact (card_le_card (inter_subset_inter sub (image_mono _ sub))).trans (sparse _ zero)
    have none : Mixing.overlap D g = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨left,right⟩ := mem_inter.mp hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp right
      exact mem (Flow.mem_ball.mpr (by simpa using Flow.Ball.single left hj))
    exact none.le.trans (Nat.zero_le _)
  have h := sum_le_sum line
  rw [Flow.overlap_total,sum_add_distrib,← sum_filter,← sum_filter] at h
  simpa [sq,show univ.filter (fun g : G => g = 0) = {0} by ext; simp] using h

end ModularGame.Smooth
