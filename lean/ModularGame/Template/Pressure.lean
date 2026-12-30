import ModularGame.Template.Crossings

/-!
# Incidence counts give a computable degree bound

For a fixed shift count all shared positions, not just distinct
neighbouring records. For each vertex, count all visiting cores
and subtract those with the same start. Thus a table of counts by
vertex and by (vertex, start) evaluates the degree bound without
enumerating all pairs.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open ModularGame.Append

variable {G I : Type*} [DecidableEq G] [AddCommGroup G]
  {σ : Equiv.Perm G} {A : Finset (Core I G)} {V : Core I G → Finset G}
  {F : Finset (Rec I G)} {R X : Finset G} {d K : ℕ}

def sharing (σ : Equiv.Perm G) (V : Core I G → Finset G) (v : G) (a b : Rec I G) :=
  v ∈ V a.1 ∧ v ∈ V b.1 ∧ start σ a ≠ start σ b

def visiting (V : Core I G → Finset G) (F : Finset (Rec I G)) (v : G) :=
  F.filter (fun a => v ∈ V a.1)

theorem sharing_fee (σ : Equiv.Perm G) (V : Core I G → Finset G) (v : G) (F : Finset (Rec I G)) :
    bill (sharing σ V v) F =
      bill (fun a b => start σ a ≠ start σ b) (visiting V F v) := by
  rw [bill_ite,bill_ite,visiting,sum_filter]
  apply sum_congr rfl
  intro a _
  rw [sum_filter]
  by_cases ha : v ∈ V a.1
  · rw [ite_eq_left ha]
    apply sum_congr rfl
    intro b _
    by_cases hb : v ∈ V b.1 <;> simp [sharing,ha,hb]
  simp [sharing,ha]

variable [Fintype I] [Fintype G]

theorem share_bill (inside : F ⊆ A ×ˢ X) (size : ∀ a ∈ A, (V a).card ≤ d)
    (through : Through A V d) (bound : Append.limit R X K) (σ : Equiv.Perm G) :
    ∑ h, ∑ v, bill (sharing σ V v) (onAxis F (start σ) R h) ≤
      F.card * (d*(Fintype.card I*d)*K) := by
  let E (v : G) := visiting V F v
  have each (v : G) : (∑ h, bill (sharing σ V v) (onAxis F (start σ) R h)) ≤
      (E v).card*(Fintype.card I*d*K) := by
    have eq (h : G) : visiting V (onAxis F (start σ) R h) v =
        onAxis (E v) (start σ) R h := by ext a; simp [visiting,onAxis,E,and_comm,and_assoc]
    simp only [sharing_fee,eq]
    apply overlap_bill (fun _ _ h => h)
    intro a _
    have sub : adjacent (fun b c => start σ b ≠ start σ c) (E v) a ⊆
        (A.filter (fun c => v ∈ V c)) ×ˢ X := by
      intro b hb
      obtain ⟨hit,_⟩ := mem_adjacent.mp hb
      obtain ⟨mem,vis⟩ := mem_filter.mp hit
      obtain ⟨old,first⟩ := mem_product.mp (inside mem)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨old,vis⟩,first⟩
    apply (sum_le_sum_of_subset sub).trans
    rw [sum_product]
    apply le_trans _ (Nat.mul_le_mul_right K (through v))
    apply sum_le_card_nsmul
    intro b _
    apply le_trans _ (bound (start σ a-σ b.2))
    apply sum_le_sum
    intro x _
    change overlap0 R (start σ a-(σ b.2-x)) ≤ _
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
  have total : ∑ v, (E v).card ≤ F.card*d := by
    simp only [E,visiting,card_filter]
    rw [sum_comm]
    apply sum_le_card_nsmul
    intro a ha
    simpa using size _ (mem_product.mp (inside ha)).1
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) (fun v _ => each v)).trans
  rw [← sum_mul]
  exact (Nat.mul_le_mul_right _ total).trans (le_of_eq (by ring))

def pressure (σ : Equiv.Perm G) (V : Core I G → Finset G)
    (F : Finset (Rec I G)) (a : Rec I G) :=
  (adjacent sameTemplate F a).card +
  ((adjacent sameLabel F a).card +
  ((adjacent (sameStart σ) F a).card +
  ((∑ v, (adjacent (sharing σ V v) F a).card) +
  ((adjacent (beforeHit σ V) F a).card + (adjacent (fun b c => beforeHit σ V c b) F a).card))))

omit [Fintype I] [DecidableEq G] in
theorem pressure_total (σ : Equiv.Perm G) (V : Core I G → Finset G) (F : Finset (Rec I G)) :
    ∑ a ∈ F, pressure σ V F a = bill sameTemplate F +
      (bill sameLabel F + (bill (sameStart σ) F +
        ((∑ v, bill (sharing σ V v) F) + (bill (beforeHit σ V) F + bill (beforeHit σ V) F)))) := by
  simp only [pressure,sum_add_distrib]
  rw [sum_comm (s:=F) (t:=univ)]
  unfold bill
  rw [show (∑ a ∈ F, (adjacent (fun b c => beforeHit σ V c b) F a).card) = _ from
    bill_flip (beforeHit σ V) F]
  rfl

omit [Fintype I] in
theorem pressure_dom (σ : Equiv.Perm G) (V : Core I G → Finset G)
    (F : Finset (Rec I G)) (a : Rec I G) : (adjacent (conflict σ V) F a).card ≤ pressure σ V F a := by
  have two (C D : Rec I G → Rec I G → Prop) :
      (adjacent (fun b c => C b c ∨ D b c) F a).card ≤
        (adjacent C F a).card + (adjacent D F a).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro b hb
    obtain ⟨hit,u|u⟩ := mem_adjacent.mp hb
    · exact mem_union_left _ (mem_adjacent.mpr ⟨hit,u⟩)
    exact mem_union_right _ (mem_adjacent.mpr ⟨hit,u⟩)
  have core : (adjacent (coreHit σ V) F a).card ≤ ∑ v, (adjacent (sharing σ V v) F a).card := by
    apply le_trans _ (card_biUnion_le (s:=univ) (t:=fun v => adjacent (sharing σ V v) F a))
    apply card_le_card
    intro b hb
    obtain ⟨hit,ne,bad⟩ := mem_adjacent.mp hb
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp bad
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_adjacent.mpr ⟨hit,hv,hw,ne⟩⟩
  unfold pressure conflict
  refine (two _ _).trans (Nat.add_le_add le_rfl ?_)
  refine (two _ _).trans (Nat.add_le_add le_rfl ?_)
  refine (two _ _).trans (Nat.add_le_add le_rfl ?_)
  exact (two _ _).trans (Nat.add_le_add core (two _ _))

end ModularGame.Template
