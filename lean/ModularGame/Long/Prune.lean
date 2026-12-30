import ModularGame.Long.Independent

/-!
# Removing paths through forbidden destinations

The same quadratic bound controls both the paths removed and
the pairs of remaining paths with a common visited vertex.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Smooth Endpoints
variable {J V G : Type*} [Fintype J] [DecidableEq V] [DecidableEq G] [Fintype G]
  {seen : J → Finset G} {T : Finset G} {A : ℝ} {N : ℕ}

def crowd (seen : J → Finset V) (w : V) := univ.filter (fun i => w ∈ seen i)

def volume (seen : J → Finset G) := ∑ w, (crowd seen w).card^2

theorem volume_bound {a b : G → ℝ}
    (cap : ∀ w, ((crowd seen w).card:ℝ) ≤ a w + b w) :
    (volume seen:ℝ) ≤ 2*(energy a + energy b) := by
  simp only [volume,energy,Nat.cast_sum,Nat.cast_pow,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro w _
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) (cap w) 2,sq_nonneg (a w - b w)]

variable [DecidableEq J]

def remove (seen : J → Finset G) (T : Finset G) :=
  T.biUnion (crowd seen)

def keep (seen : J → Finset G) (T : Finset G) := univ \ remove seen T

omit [Fintype G] in
theorem kept_clear {j : J} (mem : j ∈ keep seen T) : Disjoint (seen j) T := by
  apply disjoint_left.mpr
  intro w a b
  exact (mem_sdiff.mp mem).2 (mem_biUnion.mpr ⟨w,b,mem_filter.mpr ⟨mem_univ _,a⟩⟩)

theorem remove_bound (seen : J → Finset G) (T : Finset G) :
    (remove seen T).card^2 ≤ T.card * volume seen := by
  have sq := sum_mul_sq_le_sq_mul_sq T (fun _ => 1) (fun w => (crowd seen w).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at sq
  apply (Nat.pow_le_pow_left (card_biUnion_le (s:=T) (t:=crowd seen)) 2).trans
  exact sq.trans (Nat.mul_le_mul_left _ (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))

theorem keep_bound (many : N ≤ 4*Fintype.card J)
    (room : 64*(T.card * volume seen) ≤ N^2) :
    N ≤ 8*(keep seen T).card := by
  have low : 8*(remove seen T).card ≤ N := by
    by_contra! h
    have := Nat.mul_le_mul_left 64 (remove_bound seen T)
    nlinarith only [this,room,Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
  rw [keep,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

def clash (seen : J → Finset G) := univ.biUnion (fun w => (crowd seen w).offDiag)

theorem clash_bound (seen : J → Finset G) : (clash seen).card ≤ volume seen := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro w _
  rw [offDiag_card,sq]
  exact Nat.sub_le _ _

theorem clash_ne (seen : J → Finset G) (p : J × J) (hp : p ∈ clash seen) : p.1 ≠ p.2 := by
  obtain ⟨w,_,h⟩ := mem_biUnion.mp hp
  exact (mem_offDiag.mp h).2.2

theorem clash_symm (seen : J → Finset G) : Mirror (clash seen) := by
  intro a b h
  obtain ⟨w,hw,hit⟩ := mem_biUnion.mp h
  obtain ⟨x,y,z⟩ := mem_offDiag.mp hit
  exact mem_biUnion.mpr ⟨w,hw,mem_offDiag.mpr ⟨y,x,z.symm⟩⟩

theorem clash_disjoint {i j : J} (ne : i ≠ j) (ok : (i,j) ∉ clash seen) :
    Disjoint (seen i) (seen j) := by
  apply disjoint_left.mpr
  intro w a b
  exact ok (mem_biUnion.mpr ⟨w,mem_univ _,mem_offDiag.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,ne⟩⟩)

omit [DecidableEq J] in
theorem crowd_mono {I : Type*} [Fintype I] {f : I → J} (inj : Function.Injective f)
    {small : I → Finset V} {big : J → Finset V} (sub : ∀ i, small i ⊆ big (f i)) (w : V) :
    (crowd small w).card ≤ (crowd big w).card :=
  card_le_card_of_injOn f (fun i hi => mem_filter.mpr ⟨mem_univ _,sub i (mem_filter.mp hi).2⟩)
    inj.injOn

omit [DecidableEq J] in
theorem volume_mono {I : Type*} [Fintype I] {f : I → J} (inj : Function.Injective f)
    {small : I → Finset G} (sub : ∀ i, small i ⊆ seen (f i)) :
    volume small ≤ volume seen :=
  sum_le_sum fun w _ => Nat.pow_le_pow_left (crowd_mono inj sub w) 2

omit [DecidableEq J] [Fintype G] in
theorem load_mono {I : Type*} [Fintype I] {f : I → J} (inj : Function.Injective f)
    (u : J → G) (w : G) : Append.load (u ∘ f) w ≤ Append.load u w :=
  card_le_card_of_injOn f (fun _i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    inj.injOn

omit [DecidableEq J] in
theorem pre_mono {I : Type*} [Fintype I] {f : I → J} (inj : Function.Injective f) (u : J → G) :
    quad (fun w => (Append.load (u ∘ f) w:ℝ)) ≤ quad (fun w => (Append.load u w:ℝ)) := by
  rw [quad_sum,quad_sum]
  exact sum_le_sum fun w _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
    (load_mono inj u w)) 2

end ModularGame.Long
