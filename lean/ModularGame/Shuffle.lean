import ModularGame.SampleLoss
import Mathlib.Logic.Equiv.Fintype

/-!
# Uniform prefixes of random permutations

Choose any fixed set of z positions among the elements of A.
Under a uniform permutation of A, their images form a uniform
z-element subset. The proof works even when z is zero.
-/
open Finset
noncomputable section
namespace ModularGame.Samples

variable {G : Type*} [DecidableEq G] {A P Q : Finset G} {z : ℕ}

def shuffle (σ : Equiv.Perm ↥A) (P : Finset G) :=
  (univ.filter (fun a : ↥A => a.val ∈ P)).image (fun a => (σ a).val)

theorem shuffle_mem {σ : Equiv.Perm ↥A} {v : G} :
    v ∈ shuffle σ P ↔ ∃ a : ↥A, a.val ∈ P ∧ (σ a).val = v := by
  simp [shuffle]

theorem shuffle_sub (σ : Equiv.Perm ↥A) (P : Finset G) : shuffle σ P ⊆ A := by
  intro v hv
  obtain ⟨a,_,rfl⟩ := shuffle_mem.mp hv
  exact (σ a).property

theorem shuffle_size (sub : P ⊆ A) (σ : Equiv.Perm ↥A) : (shuffle σ P).card = P.card := by
  let S := univ.filter (fun a : ↥A => a.val ∈ P)
  have f : S.image Subtype.val = P := by
    ext v
    constructor
    · intro hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp ha).2
    exact fun h => mem_image.mpr ⟨⟨v,sub h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have inj : Function.Injective (fun a : ↥A => (σ a).val) :=
    Subtype.val_injective.comp σ.injective
  exact (card_image_of_injective S inj).trans
    ((card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card f))

theorem shuttle (h : P ∈ A.powersetCard z) (σ : Equiv.Perm ↥A) :
    shuffle σ P ∈ A.powersetCard z := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨shuffle_sub σ P,(shuffle_size sub σ).trans size⟩

theorem shuffle_one (sub : P ⊆ A) : shuffle (1 : Equiv.Perm ↥A) P = P := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := shuffle_mem.mp hv
    exact ha
  exact fun h => shuffle_mem.mpr ⟨⟨v,sub h⟩,h,rfl⟩

theorem shuffle_mul (σ τ : Equiv.Perm ↥A) (P : Finset G) :
    shuffle σ (shuffle τ P) = shuffle (σ * τ) P := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := shuffle_mem.mp hv
    obtain ⟨b,hb,eq⟩ := shuffle_mem.mp ha
    exact shuffle_mem.mpr ⟨b,hb,congrArg (fun u => (σ u).val) (Subtype.ext eq)⟩
  intro hv
  obtain ⟨b,hb,rfl⟩ := shuffle_mem.mp hv
  exact shuffle_mem.mpr ⟨τ b,shuffle_mem.mpr ⟨b,hb,rfl⟩,rfl⟩

theorem shuffle_exists (hp : P ∈ A.powersetCard z) (hq : Q ∈ A.powersetCard z) :
    ∃ σ : Equiv.Perm ↥A, shuffle σ P = Q := by
  obtain ⟨sp,np⟩ := mem_powersetCard.mp hp
  obtain ⟨sq,nq⟩ := mem_powersetCard.mp hq
  let e : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,np,nq])
  let f (a : ↥P) : ↥A := ⟨a.val,sp a.property⟩
  let g (a : ↥P) : ↥A := ⟨(e a).val,sq (e a).property⟩
  have fi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun a : ↥A => a.val) he)
  have gi : Function.Injective g := fun _ _ he =>
    e.injective (Subtype.ext (congrArg (fun a : ↥A => a.val) he))
  obtain ⟨σ,eq⟩ := Equiv.Perm.exists_extending_pair f g fi gi
  refine ⟨σ,eq_of_subset_of_card_le ?_ (by rw [shuffle_size sp,np,nq])⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := shuffle_mem.mp hv
  have same : σ a = g ⟨a.val,ha⟩ := eq ⟨a.val,ha⟩
  rw [same]
  exact (e _).property

theorem shuffle_average (hp : P ∈ A.powersetCard z) (hq : Q ∈ A.powersetCard z)
    (f : Finset G → ℝ) :
    avg (fun σ : Equiv.Perm ↥A => f (shuffle σ P)) =
      avg (fun σ : Equiv.Perm ↥A => f (shuffle σ Q)) := by
  obtain ⟨τ,rfl⟩ := shuffle_exists hp hq
  simp only [shuffle_mul]
  exact (move (Equiv.mulRight τ) (fun σ => f (shuffle σ P))).symm

theorem uniform_prefix (hp : P ∈ A.powersetCard z) (f : Finset G → ℝ) :
    avg (fun σ : Equiv.Perm ↥A => f (shuffle σ P)) =
      (∑ Q ∈ A.powersetCard z, f Q)/(A.powersetCard z).card := by
  let W := A.powersetCard z
  have equal (σ : Equiv.Perm ↥A) : ∑ Q ∈ W, f (shuffle σ Q) = ∑ Q ∈ W, f Q := by
    refine sum_bij' (fun Q _ => shuffle σ Q) (fun Q _ => shuffle σ⁻¹ Q)
      (fun _ h => shuttle h _) (fun _ h => shuttle h _) ?_ ?_ (fun _ _ => rfl)
    · intro Q h
      rw [shuffle_mul,inv_mul_cancel,shuffle_one (mem_powersetCard.mp h).1]
    intro Q h
    rw [shuffle_mul,mul_inv_cancel,shuffle_one (mem_powersetCard.mp h).1]
  have pos : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨P,hp⟩)
  rw [eq_div_iff pos.ne',mul_comm,← nsmul_eq_mul,← sum_const]
  have eq (Q : Finset G) (hq : Q ∈ W) := shuffle_average hp hq f
  rw [sum_congr rfl eq]
  simp only [avg,← sum_div]
  rw [sum_comm]
  simp only [equal,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

end ModularGame.Samples
