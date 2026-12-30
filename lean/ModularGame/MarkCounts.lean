import ModularGame.Resources

/-!
# Counting conflicts between candidate marks and paired holes

Each ordered conflict at a common shift maps injectively to a
marked pair and an arbitrary pair at the same difference.
-/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ModularGame.Marks
open Endpoints

variable {G : Type*} [DecidableEq G] [AddCommGroup G]
  {E H : Finset G} {L : G → Finset G} {h z w : G} {b : ℕ}

def negative (H : Finset G) := H.image Neg.neg

theorem mem_negative : z-w ∈ negative H ↔ w-z ∈ H := by
  constructor
  · intro mem
    obtain ⟨v,hv,eq⟩ := mem_image.mp mem
    have e : w-z = v := by rw [← neg_sub,← eq,neg_neg]
    rwa [e]
  intro mem
  exact mem_image.mpr ⟨w-z,mem,neg_sub _ _⟩

theorem card_negative (H : Finset G) : (negative H).card = H.card :=
  card_image_of_injective _ neg_injective

theorem spectrum_negative [Fintype G] (H : Finset G) (χ : AddChar G ℂ) :
    Endpoints.spectrum (negative H) χ = conj (Endpoints.spectrum H χ) := by
  rw [Endpoints.spectrum,Endpoints.spectrum,negative,sum_image neg_injective.injOn,map_sum]
  apply sum_congr rfl
  intro v _
  simpa only [zero_sub,χ.map_zero_eq_one,one_mul] using (Endpoints.cross χ 0 v).symm

def bad (E H : Finset G) (L : G → Finset G) (h : G) :=
  (eligible E H h).filter (fun w => h-w ∈ L w)

def remain (E H : Finset G) (L : G → Finset G) (h : G) :=
  eligible E H h \ bad E H L h

def level (E H : Finset G) (z : G) := eligible E (negative H) z

def marked (E H : Finset G) (L : G → Finset G) (z : G) :=
  (level E H z).filter (fun w => w-z ∈ L w)

def clash (E H : Finset G) (L : G → Finset G) (h : G) :=
  ((eligible E H h) ×ˢ (eligible E H h)).filter (fun p => h-p.2 ∈ L p.1)

theorem mem_level : w ∈ level E H z ↔ w ∈ E ∧ w-z ∈ H := by
  rw [level,mem_eligible,mem_negative]

theorem mem_remain : w ∈ remain E H L h ↔ w ∈ E ∧ h-w ∈ H ∧ h-w ∉ L w := by
  rw [remain,mem_sdiff,bad,mem_filter,mem_eligible]
  tauto

variable [Fintype G]

theorem losses (small : ∀ w ∈ E, (L w).card ≤ b) (H : Finset G) :
    ∑ h, (bad E H L h).card ≤ E.card*b := by
  have eq (h : G) : bad E H L h = E.filter (fun w => h-w ∈ H ∧ h-w ∈ L w) := by
    ext w
    simp [bad,mem_eligible,and_assoc]
  simp only [eq,card_filter]
  rw [sum_comm]
  apply le_trans _ (show (∑ _ ∈ E, b) = E.card*b by rw [sum_const,smul_eq_mul]).le
  apply sum_le_sum
  intro w hw
  rw [sum_boole,Nat.cast_id]
  exact (card_le_card_of_injOn (fun h => h-w)
    (fun _ hh => (mem_filter.mp hh).2.2)
    (fun _ _ _ _ e => sub_left_inj.mp e)).trans (small w hw)

theorem marked_count (small : ∀ w ∈ E, (L w).card ≤ b) (H : Finset G) :
    ∑ z, (marked E H L z).card ≤ E.card*b := by
  have eq (z : G) : marked E H L z = E.filter (fun w => w-z ∈ H ∧ w-z ∈ L w) := by
    ext w
    simp [marked,mem_level,and_assoc]
  simp only [eq,card_filter]
  rw [sum_comm]
  apply le_trans _ (show (∑ _ ∈ E, b) = E.card*b by rw [sum_const,smul_eq_mul]).le
  apply sum_le_sum
  intro w hw
  rw [sum_boole,Nat.cast_id]
  exact (card_le_card_of_injOn (fun z => w-z)
    (fun _ hh => (mem_filter.mp hh).2.2)
    (fun _ _ _ _ e => sub_right_inj.mp e)).trans (small w hw)

theorem charge (E H : Finset G) (L : G → Finset G) :
    ∑ h, (clash E H L h).card ≤ ∑ z, (marked E H L z).card * (level E H z).card := by
  let R (z : G) := marked E H L z ×ˢ level E H z
  let f (p : Σ _ : G, G × G) : Σ _ : G, G × G :=
    ⟨p.2.1 - (p.1-p.2.2),p.2⟩
  have e : ∑ z, (marked E H L z).card * (level E H z).card = (univ.sigma R).card := by
    simp only [card_sigma,R,card_product]
  rw [e,← card_sigma]
  apply card_le_card_of_injOn f
  · rintro ⟨h,a,c⟩ mem
    obtain ⟨both,hit⟩ := mem_filter.mp (mem_sigma.mp mem).2
    obtain ⟨ha,hc⟩ := mem_product.mp both
    obtain ⟨ae,ah⟩ := mem_eligible.mp ha
    obtain ⟨ce,ch⟩ := mem_eligible.mp hc
    change h-c ∈ L a at hit
    let z := a-(h-c)
    have one : a-z = h-c := sub_sub_cancel _ _
    have two : c-z = h-a := by unfold z; abel
    apply mem_sigma.mpr
    refine ⟨mem_univ _,mem_product.mpr ⟨mem_filter.mpr ⟨mem_level.mpr ⟨ae,?_⟩,?_⟩,
      mem_level.mpr ⟨ce,?_⟩⟩⟩
    · change a-z ∈ H
      rwa [one]
    · change a-z ∈ L a
      rwa [one]
    · change c-z ∈ H
      rwa [two]
  · rintro ⟨h,a,c⟩ _ ⟨g,b,d⟩ _ eq
    have s := congrArg (fun p : Σ _ : G, G × G => p.2) eq
    change (a,c) = (b,d) at s
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj s
    have t : a-(h-c) = a-(g-c) := congrArg Sigma.fst eq
    rw [sub_left_inj.mp (sub_right_inj.mp t)]

end ModularGame.Marks
