import ModularGame.Template.Packing

/-!
# Proposals from a fixed class of trajectories

A core is a template index and an original start. A record adds one
label from the pool. At a fixed shift the new start determines the
unused destination uniquely.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template

abbrev Core (I G : Type*) := I × G
abbrev Rec (I G : Type*) := Core I G × G

variable {G I : Type*} [DecidableEq G] [AddCommGroup G]
  {σ : Equiv.Perm G} {X R : Finset G} {A : Finset (Core I G)}
  {V : Core I G → Finset G} {d : ℕ}

def start (σ : Equiv.Perm G) (a : Rec I G) := σ a.1.2 - a.2

def records (A : Finset (Core I G)) (X : Finset G) (σ : Equiv.Perm G)
    (V : Core I G → Finset G) := (A ×ˢ X).filter (fun a => start σ a ∉ V a.1)

theorem mem_records {a : Rec I G} :
    a ∈ records A X σ V ↔ a.1 ∈ A ∧ a.2 ∈ X ∧ start σ a ∉ V a.1 := by
  simp [records,and_assoc]

theorem record_count (σ : Equiv.Perm G) (small : ∀ a ∈ A, (V a).card ≤ d)
    (many : 2*d ≤ X.card) :
    A.card * X.card ≤ 2*(records A X σ V).card := by
  have one (a : Core I G) (ha : a ∈ A) :
      X.card ≤ 2*(∑ x ∈ X, if start σ (a,x) ∉ V a then 1 else 0) := by
    have le : (X.filter (fun x => start σ (a,x) ∈ V a)).card ≤ d := by
      apply le_trans _ (small a ha)
      apply card_le_card_of_injOn (fun x => start σ (a,x))
      · exact fun _ h => (mem_filter.mp h).2
      · exact fun _ _ _ _ h => sub_right_inj.mp h
    have eq := card_filter_add_card_filter_not (s:=X) (fun x => start σ (a,x) ∈ V a)
    rw [sum_boole,Nat.cast_id]
    omega
  have h := sum_le_sum one
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  rw [records,card_filter,sum_product]
  exact h

def vertices (σ : Equiv.Perm G) (V : Core I G → Finset G) (a : Rec I G) :=
  insert (start σ a) (V a.1)

def sameTemplate (a b : Rec I G) := a.1.1 = b.1.1

def sameLabel (a b : Rec I G) := a.2 = b.2

def sameStart (σ : Equiv.Perm G) (a b : Rec I G) := start σ a = start σ b

def coreHit (σ : Equiv.Perm G) (V : Core I G → Finset G) (a b : Rec I G) :=
  start σ a ≠ start σ b ∧ ¬Disjoint (V a.1) (V b.1)

def beforeHit (σ : Equiv.Perm G) (V : Core I G → Finset G) (a b : Rec I G) :=
  start σ a ≠ start σ b ∧ start σ b ∈ V a.1

def conflict (σ : Equiv.Perm G) (V : Core I G → Finset G) (a b : Rec I G) :=
  sameTemplate a b ∨ sameLabel a b ∨ sameStart σ a b ∨ coreHit σ V a b ∨
    beforeHit σ V a b ∨ beforeHit σ V b a

omit [DecidableEq G] in
theorem conflict.refl (σ : Equiv.Perm G) (V : Core I G → Finset G) (a : Rec I G) :
    conflict σ V a a := .inl rfl

omit [DecidableEq G] in
theorem conflict.symm (σ : Equiv.Perm G) (V : Core I G → Finset G) (a b : Rec I G)
    (bad : conflict σ V a b) : conflict σ V b a := by
  rcases bad with h | h | h | ⟨ne,h⟩ | h | h
  · exact .inl h.symm
  · exact .inr (.inl h.symm)
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inr (.inr (.inl ⟨ne.symm,fun d => h d.symm⟩)))
  · exact .inr (.inr (.inr (.inr (.inr h))))
  exact .inr (.inr (.inr (.inr (.inl h))))

theorem apart {a b : Rec I G} (good : ¬ conflict σ V a b) :
    a.1.1 ≠ b.1.1 ∧ a.2 ≠ b.2 ∧ Disjoint (vertices σ V a) (vertices σ V b) := by
  simp only [conflict,not_or,sameTemplate,sameLabel,sameStart] at good
  obtain ⟨i,x,ne,ch,bh,bh'⟩ := good
  refine ⟨i,x,disjoint_left.mpr ?_⟩
  intro v hv hw
  rcases mem_insert.mp hv with aa|aa <;> rcases mem_insert.mp hw with bb|bb
  · exact ne (aa.symm.trans bb)
  · exact bh' ⟨Ne.symm ne,aa ▸ bb⟩
  · exact bh ⟨ne,bb ▸ aa⟩
  exact ch ⟨ne,fun h => disjoint_left.mp h aa bb⟩

omit [DecidableEq G] in
theorem record_unique {a b : Rec I G} (i : a.1.1 = b.1.1)
    (x : a.2 = b.2) (same : start σ a = start σ b) : a = b := by
  rw [start,start,x] at same
  exact Prod.ext (Prod.ext i (σ.injective (sub_left_inj.mp same))) x

variable [Fintype I] {E : Finset (Rec I G)}

theorem start_cap (sub : E ⊆ A ×ˢ X) (σ : Equiv.Perm G) (v : G) :
    (E.filter (fun a => start σ a = v)).card ≤ Fintype.card I * X.card := by
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn (fun a => (a.1.1,a.2))
  · exact fun _ h => mem_product.mpr ⟨mem_univ _,(mem_product.mp (sub (mem_filter.mp h).1)).2⟩
  intro a ha b hb eq
  exact record_unique (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem start_bill (sub : E ⊆ A ×ˢ X) (σ : Equiv.Perm G) :
    bill (sameStart σ) E ≤ E.card*(Fintype.card I * X.card) := by
  apply sum_le_card_nsmul
  intro a _
  apply le_trans _ (start_cap sub σ (start σ a))
  apply card_le_card
  intro b hb
  obtain ⟨inside,eq⟩ := mem_adjacent.mp hb
  exact mem_filter.mpr ⟨inside,eq.symm⟩

theorem label_bill (E : Finset (Rec I G)) (σ : Equiv.Perm G) (R : Finset G) (h : G) :
    bill sameLabel (onAxis E (start σ) R h) ≤
      (onAxis E (start σ) R h).card * (Fintype.card I*R.card) := by
  apply sum_le_card_nsmul
  intro a _
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn (fun b => (b.1.1,h-start σ b))
  · exact fun _ hb => mem_product.mpr ⟨mem_univ _,(mem_filter.mp (mem_adjacent.mp hb).1).2⟩
  intro b hb c hc eq
  exact record_unique (Prod.mk.inj eq).1
    ((mem_adjacent.mp hb).2.symm.trans (mem_adjacent.mp hc).2)
    (sub_right_inj.mp (Prod.mk.inj eq).2)

end ModularGame.Template
