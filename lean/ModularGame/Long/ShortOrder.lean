import ModularGame.Long.Tables

/-!
# Recording payments for the short-walk case
-/
open Finset
noncomputable section
namespace ModularGame.Long.Short
open Samples Scale Virtual Matching

def Pay {I : Type*} (X : Finset I) (w : ℕ) (A : Finset I) := A ⊆ X ∧ A.card ≤ time w+1

def price (w L : ℕ) := 2^51 * (1+1) * (256+1) * w^3 * L

theorem price_bound {w Λ : ℕ} (L : ℕ) (lo : 16 ≤ w) (large : w^100 ≤ Λ) : 2*price w L ≤ L*Λ := by
  let c := 2*2^51*(1+1)*(256+1)
  have size : c ≤ w^97 :=
    (show c ≤ 16^97 by decide).trans (Nat.pow_le_pow_left lo 97)
  have hi := (Nat.mul_le_mul_right (w^3) size).trans
    (by rw [← pow_add]; exact large : w^97*w^3 ≤ Λ)
  unfold price
  unfold c at hi
  linarith only [Nat.mul_le_mul_left L hi]

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] {M N : Matching I G} {x : I → G} {X : Finset I}
  {w L Λ : ℕ} {σ : Equiv.Perm G} {h : G} {p : G → Offer I G}

abbrev Size (M : Matching I G) (X : Finset I) (w L : ℕ) :=
  Setting (Fintype.card G) M.holes.card X.card w 1 L

abbrev Count (M : Matching I G) (L : ℕ) := Scale.quota (Fintype.card G) M.holes.card L

abbrev Score (M : Matching I G) (x : I → G) (X : Finset I) (w L : ℕ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X (Count M L) (time w))
    (p : G → Offer I G) :=
  Candidates M x X (Count M L) (time w) (moment 256 w) (Scale.load 1 w (Count M L)) σ h z p

theorem ordered (ok : M.Valid x) (s : Size M X w L)
    {z : Experiment M x X (Count M L) (time w)} (cand : Score M x X w L σ h z p) :
    let E := surviving σ (values x X) h z
    Spin.Ordered E M.holes (markedHoles M x h p) (conflicts M p E) (ratio 1 w)
      (fun k S N => Series.Executed M N x h k X (M.holes.card ⌈/⌉ L) (price w L) (Pay X w) S
        (fun T q => q = p ∧ T ⊆ E ∧ Score M x X w L σ h z q)) := by
  intro E k π clean
  obtain ⟨⟨A,run⟩,after⟩ := cand.ordered ok s.range.mp _ _ _ clean
  let ℓ := M.holes.card ⌈/⌉ L
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (min_le_right ℓ A.card)
  obtain ⟨T,N,fee,b,g⟩ := after A run ℓ S sub sz
  have large := gain_bound s g
  have bound : M.holes.card ≤ L*ℓ := by rw [mul_comm]; exact Few.ceil_lower s.lp _
  rw [min_eq_right bound] at large
  refine ⟨N,A,run,S,sub,b.cap,large.trans (Nat.mul_le_mul_left _ (card_le_card b.run.sub)),
    p,T,fee,b.run,⟨rfl,b.sub,cand⟩,?_⟩
  intro v hv
  refine ⟨(p v).labels,⟨(b.run.chosen.ready v hv).fresh,?_⟩,Subset.rfl⟩
  exact (p v).labels_size.trans (cand.pool.short v (b.sub hv))

end ModularGame.Long.Short
