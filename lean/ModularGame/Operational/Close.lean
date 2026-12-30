import ModularGame.Operational.Sweep

/-!
# Capping and closing a greedily selected family

For a nonempty scan result, take the permitted number of offers.
Realize them by the two reflections, then test the actual increase
in the matching against the prescribed integer threshold.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Endpoints Long Virtual

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {M N : Matching I G} {x : I → G} {h k : G} {X : Finset I} {S T E : Finset G}
  {p : G → Offer I G} {ℓ D fee : ℕ} {pay : Finset I → Prop}
  {L : G → Finset G} {C : Finset (G×G)}

abbrev CoveredOffers (pay : Finset I → Prop) (p : G → Offer I G) (S : Finset G) :=
  ∀ w ∈ S, ∃ Y, pay Y ∧ (p w).labels ⊆ Y

theorem progress_of_gain (ok : M.Valid x) (mp : 0 < M.holes.card)
    (g : Gain M N x h k X p S T fee) (size : S.card ≤ ℓ)
    (covered : CoveredOffers pay p S) (pass : M.holes.card ≤ D*T.card) :
    Progress M x ℓ D pay N := by
  have full := Long.progress ok mp g size
    (pass.trans (Nat.mul_le_mul_left D (card_le_card g.sub))) covered
  have eq : M.holes.card - N.holes.card = T.card := by
    have le := g.valid.card_used_le
    rw [g.valid.card_holes,ok.card_holes,g.count]
    rw [g.count] at le
    omega
  exact ⟨full.valid,full.less,full.cap,by rwa [eq],full.run⟩

variable [Nonempty I]

def closeOffers (ok : M.Valid x) (mp : 0 < M.holes.card) (D : ℕ)
    (chosen : Chosen M x h k X p S) (size : S.card ≤ ℓ)
    (covered : CoveredOffers pay p S) : Spin (Progress M x ℓ D pay) :=
  let step := chosen.realize ok
  let g := step.choose_spec.choose_spec.choose_spec
  Spin.test (M.holes.card ≤ D*step.choose.card)
    (fun pass => Spin.accept (progress_of_gain ok mp g size covered pass))

theorem closeOffers_mass (ok : M.Valid x) (mp : 0 < M.holes.card) (D : ℕ)
    (chosen : Chosen M x h k X p S) (size : S.card ≤ ℓ)
    (covered : CoveredOffers pay p S) (many : 2*M.holes.card ≤ D*S.card) :
    1 ≤ (closeOffers ok mp D chosen size covered).mass := by
  let step := chosen.realize ok
  have enough : M.holes.card ≤ D*step.choose.card := by
    have half := step.choose_spec.choose_spec.choose_spec.size
    linarith only [many,Nat.mul_le_mul_left D half]
  unfold closeOffers Spin.test
  dsimp only
  rw [dite_eq_left enough]
  exact le_rfl

/-- The selected offers themselves, with their own paid occurrence sets. -/
abbrev Factory (M : Matching I G) (x : I → G) (h : G) (X : Finset I)
    (ℓ : ℕ) (pay : Finset I → Prop) (E : Finset G) (L : G → Finset G)
    (C : Finset (G×G)) :=
  ∀ k S, Marks.Result E M.holes L C (E.card*M.holes.card) k S →
    ∀ T ⊆ S, T.card ≤ ℓ → {p : G → Offer I G //
      Chosen M x h k X p T ∧ CoveredOffers pay p T}

def closeScan (ok : M.Valid x) (mp : 0 < M.holes.card) (D : ℕ) (sym : Mirror C)
    (provide : Factory M x h X ℓ pay E L C) : Action E M.holes L C (Progress M x ℓ D pay) :=
  fun k S run => Spin.test (0 < S.card) fun sp =>
    let sub := exists_subset_card_eq (min_le_right ℓ S.card)
    let size := sub.choose_spec.2.le.trans (min_le_left _ _)
    let offers := provide k S (asResult sym run sp) sub.choose sub.choose_spec.1 size
    closeOffers ok mp D offers.property.1 size offers.property.2

theorem closeScan_mass (ok : M.Valid x) (mp : 0 < M.holes.card) (D : ℕ)
    (sym : Mirror C) (provide : Factory M x h X ℓ pay E L C) (ep : 0 < E.card)
    {r : ℕ} (big : ∀ k S, Marks.Result E M.holes L C r k S →
      2*M.holes.card ≤ D*min ℓ S.card) :
    packRate E M.holes L C r ≤ (sweep ep mp (closeScan ok mp D sym provide)).mass := by
  apply sweep_mass ep mp _ _ sym
  intro k S run result
  have sp := Nat.pos_of_mul_pos_left ((Nat.mul_pos ep mp).trans_le result.size)
  rw [closeScan,Spin.test,dite_eq_left sp]
  apply closeOffers_mass
  rw [(exists_subset_card_eq (min_le_right ℓ S.card)).choose_spec.2]
  exact big _ _ result

end ModularGame.Operational
