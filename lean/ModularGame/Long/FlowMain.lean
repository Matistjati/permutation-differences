import ModularGame.Long.Scale

/-!
# Flow continuations at the stated logarithmic capacities

From the spectral and size assumptions on the two sets, the proof
constructs every smoothing kernel. The conclusion averages over the
common reflection and all packets. It includes the path count, exact
start multiplicities as upper bounds, and both quadratic estimates.
-/
open Finset Matrix
noncomputable section
namespace ModularGame.Long
open Samples Scale Smooth

variable {α G : Type*} [Fintype α] [Nonempty α]
  [DecidableEq G] [Fintype G] [AddCommGroup G]
  {D U : Finset G} {d A w L : ℕ} {x : α → G} {E : Finset (AddChar G ℂ)}

omit [Nonempty α] in
theorem scaled_rows (spread : Spread (law x) E (time w))
    (thin : (1+2*E.card)*d ≤ w * Fintype.card G) (σ : Equiv.Perm G) (t : G) :
    quad ((short (law x) σ (time w)).row t) * d ≤ w := by
  apply (mul_le_mul_of_nonneg_right (spread σ t) (Nat.cast_nonneg _)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast thin

theorem flow_continuations
    (s : Setting (Fintype.card G) U.card (Fintype.card α) w A L)
    (wide : 131072*A*w^2 ≤ L) (lo : 1024 ≤ w)
    (inj : Function.Injective x) (spread : Spread (law x) E (time w))
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum U χ‖^2 ≤ Few.spectral U.card w)
    (thin : (1+2*E.card)*d ≤ w * Fintype.card G)
    (ds : 16*w^10 ≤ d) (le : d ≤ Scale.quota (Fintype.card G) U.card L)
    (ne : D.Nonempty) (reach : Scale.quota (Fintype.card G) U.card L ≤ (Flow.reach D).card)
    (seed : d ≤ 2*(Flow.ball D w).card) (σ : Equiv.Perm G) :
    let Q := Scale.quota (Fintype.card G) U.card L
    let C := rounds Q d*w^10
    avg (fun h => avg (fun z : Draws α U Q (time w) =>
      flag (¬ FlowReady σ x D (w^6) C (Few.spectral U.card w) (Scale.load A w Q) h z))) ≤
      1/2 := by
  have wp := s.range.wp
  have dp : 0 < d := lt_of_lt_of_le (by positivity) ds
  obtain ⟨μ,tests,a,small⟩ := scheme ne s.big dp le reach seed
  exact flow_trial a small inj σ (scaled_rows spread thin σ) flat (trial s wide lo ds le)

end ModularGame.Long
