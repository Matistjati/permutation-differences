import ModularGame.OwnerPoint
import ModularGame.Differences

/-!
# Within-step energy for two exchanges

Counts are unnormalized. Each recorded owner contributes the indicator
of a translate of the second pool. Distinct first labels with recorded
owners give different translates. The diagonal counts at most |X||Y|
and the other pairs are bounded by the maximum nonzero difference count.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching Mixing

variable {G I : Type*} [AddCommGroup G] [DecidableEq G]
  {M : Matching I G} {x : I → G} {R : G → Option G} {X Y : Finset G}
  {v v' : Option G} {d t : G} {Δ : ℕ}

def shift (Y : Finset G) : Option G → Finset G
  | none => ∅
  | some v => Y.image (fun y => v+y)

def row (X Y : Finset G) (R : G → Option G) (d : G) :=
  ∑ a ∈ X, if d ∈ shift Y (R a) then 1 else 0

def Separate (R : G → Option G) :=
  ∀ a b v, R a = some v → R b = some v → a = b

def Sparse (Y : Finset G) (Δ : ℕ) :=
  ∀ z ≠ 0, overlap Y z ≤ Δ

theorem shift_bound (Y : Finset G) (v : Option G) : (shift Y v).card ≤ Y.card := by
  cases v with
  | none => simp [shift]
  | some v => exact card_image_le

theorem shift_mem : d ∈ shift Y v ↔ ∃ y ∈ Y, v = some (d-y) := by
  cases v with
  | none => simp [shift]
  | some v => simp only [shift,mem_image,Option.some.injEq,eq_sub_iff_add_eq]

theorem shift_pair (sparse : Sparse Y Δ) (ne : ∀ a, v = some a → v' ≠ some a) :
    (shift Y v ∩ shift Y v').card ≤ Δ := by
  cases v with
  | none => simp [shift]
  | some a =>
    cases v' with
    | none => simp [shift]
    | some b =>
      have diff : b-a ≠ 0 := sub_ne_zero.mpr (fun h => ne a rfl (congrArg some h))
      apply le_trans _ (sparse _ diff)
      apply card_le_card_of_injOn (fun d => d-a)
      · intro d hd
        obtain ⟨left,right⟩ := mem_inter.mp hd
        obtain ⟨y,hy,e⟩ := mem_image.mp left
        obtain ⟨z,hz,f⟩ := mem_image.mp right
        change a+y = d at e
        change b+z = d at f
        refine mem_inter.mpr ⟨by change d-a ∈ Y; rwa [← e,add_sub_cancel_left],mem_image.mpr ⟨z,hz,?_⟩⟩
        rw [← f]
        abel_nf
      · exact fun _ _ _ _ h => sub_left_inj.mp h

variable [Fintype G]

theorem row_mass (X Y : Finset G) (R : G → Option G) :
    ∑ d, row X Y R d ≤ X.card*Y.card := by
  unfold row
  rw [sum_comm]
  apply le_trans (b:=∑ _ ∈ X, Y.card)
  · apply sum_le_sum
    intro a _
    rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
    exact shift_bound _ _
  rw [sum_const,smul_eq_mul]

theorem row_energy (sep : Separate R) (sparse : Sparse Y Δ) (X : Finset G) :
    ∑ d, row X Y R d ^ 2 ≤ X.card * (Y.card+X.card*Δ) := by
  let f (a d : G) : ℕ := if d ∈ shift Y (R a) then 1 else 0
  have pair (a b : G) : ∑ d, f a d * f b d ≤ (if b = a then Y.card else 0) + Δ := by
    have e (d : G) : f a d * f b d =
        if d ∈ shift Y (R a) ∩ shift Y (R b) then 1 else 0 := by
      unfold f
      simp only [mem_inter]
      split_ifs <;> simp_all
    simp only [e]
    rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
    split
    next eq =>
      rw [eq,inter_self]
      exact (shift_bound _ _).trans (Nat.le_add_right _ _)
    next ne =>
      rw [zero_add]
      exact shift_pair sparse (fun v ha hb => ne (sep _ _ v hb ha))
  have one (a : G) : ∑ b ∈ X, ∑ d, f a d * f b d ≤ Y.card+X.card*Δ := by
    apply (sum_le_sum (s:=X) (fun b _ => pair a b)).trans
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq']
    exact Nat.add_le_add_right (by split <;> simp) _
  have bound := sum_le_card_nsmul X (fun a => ∑ b ∈ X, ∑ d, f a d * f b d)
    _ (fun a _ => one a)
  rw [smul_eq_mul] at bound
  apply le_trans _ bound
  change ∑ d, (∑ a ∈ X, f a d)^2 ≤ _
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun _ _ => (sum_comm).le

omit [DecidableEq G] [Fintype G] in
theorem owner_sep (ok : M.Valid x) (t : G) : Separate (fun a => owner M x (t+a)) := by
  intro a b v ha hb
  exact add_left_cancel (((owner_eq ok).mp ha).unique ok ((owner_eq ok).mp hb))

end ModularGame.Many
