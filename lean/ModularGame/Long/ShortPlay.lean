import ModularGame.Long.ShortOrder

/-!
# The prepared short-walk trial as a law on successful matchings
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Long.Short
open Samples Scale Virtual Matching

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] {M : Matching I G} {x : I → G} {X : Finset I}
  {w L Λ : ℕ} {σ : Equiv.Perm G} {h : G} {p : G → Offer I G}

def select (ok : M.Valid x) (s : Size M X w L) (large : w^100 ≤ Λ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X (Count M L) (time w))
    (p : G → Offer I G) :
    Spin (Progress M x (M.holes.card ⌈/⌉ L) (L*Λ) (Pay X w)) :=
  Spin.test (Score M x X w L σ h z p) (fun cand =>
    Spin.scan cand.pos s.range.mp (ordered ok s cand)
      (fun _ _ _ out => (out.progress ok s.range.mp).mono
        (price_bound L s.lo large) (fun _ q => q)))

theorem select_mass (ok : M.Valid x) (s : Size M X w L) (large : w^100 ≤ Λ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X (Count M L) (time w))
    (p : G → Offer I G) :
    (select ok s large σ h z p).mass =
      Samples.score M x X (Count M L) (time w) (moment 256 w) (Scale.load 1 w (Count M L))
        (ratio 1 w) σ h z p := by
  by_cases cand : Score M x X w L σ h z p
  · rw [select,Spin.test,dite_eq_left cand]
    erw [Spin.scan_mass]
    rw [Samples.score,ite_eq_left cand]
  rw [select,Spin.test,dite_eq_right cand,Samples.score,ite_eq_right cand]
  rfl

variable [Nonempty ↥X]

def play (ok : M.Valid x) (s : Size M X w L) (large : w^100 ≤ Λ)
    (policy : Policy x X (Count M L) (time w)) :
    Spin (Progress M x (M.holes.card ⌈/⌉ L) (L*Λ) (Pay X w)) :=
  Spin.draw (fun h => Spin.draw (fun z =>
    select ok s large (policy.complete M) h z (policy.propose M h z)))

theorem play_mass (ok : M.Valid x) (s : Size M X w L) (large : w^100 ≤ Λ)
    (policy : Policy x X (Count M L) (time w)) :
    (play ok s large policy).mass =
      policy.rate (moment 256 w) (Scale.load 1 w (Count M L)) (ratio 1 w) M := by
  simp only [play,Spin.draw,select_mass,Policy.rate]

end ModularGame.Long.Short
