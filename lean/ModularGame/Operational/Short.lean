import ModularGame.Operational.Close
import ModularGame.Operational.Prepare
import ModularGame.Long.ShortRun

/-!
# Short trials without load or spectrum screens

For every nonempty endpoint set the supplied policy gives an
actual valid offer per endpoint. We run the full greedy scan and
accept based on the observed gain. The candidate inequalities
are used only to compare the resulting mass with the analysis.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Scale Virtual Long Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] {M N : Matching I G} {x : I → G} {X : Finset I}
  {m w L Λ : ℕ} {σ : Equiv.Perm G} {h : G} {p : G → Offer I G}

namespace ShortWalk

variable {z : Experiment M x X (Short.Count M L) (time w)}

def offers (free : Disjoint M.used X)
    (sel : ∃ owner, Selection M x X (Short.Count M L) (time w) σ h z p owner) :
    let E := surviving σ (values x X) h z
    Factory M x h X (M.holes.card ⌈/⌉ L) (Short.Pay X w)
      E (markedHoles M x h p) (conflicts M p E) :=
  fun _ _ result _ sub _ =>
    let chosen := (chosen_of_result free (fun v hv => (sel.choose_spec.chosen v hv).2.1)
      result).restrict sub
    ⟨p,chosen,fun v hv => ⟨(p v).labels,⟨(chosen.ready v hv).fresh,
      (p v).labels_size.trans (Nat.succ_le_succ (sel.choose_spec.chosen v
        (result.sub (sub hv))).2.2.1)⟩,Subset.rfl⟩⟩

omit [Nonempty I] in
theorem enough (s : Short.Size M X w L) (large : w^100 ≤ Λ)
    (cand : Short.Score M x X w L σ h z p) :
    let E := surviving σ (values x X) h z
    ∀ k S, Marks.Result E M.holes (markedHoles M x h p) (conflicts M p E)
      (ratio 1 w) k S → 2*M.holes.card ≤ (L*Λ)*min (M.holes.card ⌈/⌉ L) S.card := by
  intro E k S result
  let ℓ := M.holes.card ⌈/⌉ L
  let C := moment 256 w
  have bulk : sufficient (Fintype.card G) M.holes.card (Short.Count M L) C
      (ratio 1 w) ℓ (min ℓ S.card) := by
    rcases le_total ℓ S.card with le|le
    · exact .inl (by rw [min_eq_left le]; omega)
    right
    rw [min_eq_right le]
    have hi : M.holes.card * Short.Count M L ≤ 32*C*E.card := cand.size
    linarith only [Nat.mul_le_mul_right M.holes.card hi,
      Nat.mul_le_mul_left (32*C) result.size,
      Nat.zero_le (C*Fintype.card G*(1+8*ratio 1 w)*S.card)]
  have low : M.holes.card ≤ L*ℓ := by rw [mul_comm]; exact Few.ceil_lower s.lp _
  have gain := gain_bound s (K:=256) bulk
  rw [min_eq_right low] at gain
  exact (Nat.mul_le_mul_left 2 gain).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Short.price_bound L s.lo large))

def sample (ok : M.Valid x) (free : Disjoint M.used X) (s : Short.Size M X w L) (Λ : ℕ)
    (policy : Policy x X (Short.Count M L) (time w))
    (h : G) (z : Experiment M x X (Short.Count M L) (time w)) :
    Spin (Progress M x (M.holes.card ⌈/⌉ L) (L*Λ) (Short.Pay X w)) :=
  let E := surviving (policy.complete M) (values x X) h z
  Spin.test (0 < E.card) fun ep =>
    sweep ep s.range.mp (closeScan ok s.range.mp (L*Λ) (Virtual.mirror _ _ _)
      (offers free (policy.selected M ok h z ep)))

theorem sample_mass (ok : M.Valid x) (free : Disjoint M.used X) (s : Short.Size M X w L)
    (large : w^100 ≤ Λ) (policy : Policy x X (Short.Count M L) (time w))
    (h : G) (z : Experiment M x X (Short.Count M L) (time w)) :
    Samples.score M x X (Short.Count M L) (time w) (moment 256 w)
      (Scale.load 1 w (Short.Count M L)) (ratio 1 w) (policy.complete M) h z
      (policy.propose M h z) ≤ (sample ok free s Λ policy h z).mass := by
  unfold Samples.score
  split
  · rename_i cand
    unfold sample
    dsimp only
    rw [Spin.test,dite_eq_left cand.pos]
    exact closeScan_mass _ _ _ _ _ _ (enough s large cand)
  exact (sample ok free s Λ policy h z).nn

variable [Nonempty ↥X]

def play (ok : M.Valid x) (free : Disjoint M.used X) (s : Short.Size M X w L) (Λ : ℕ)
    (policy : Policy x X (Short.Count M L) (time w)) :
    Spin (Progress M x (M.holes.card ⌈/⌉ L) (L*Λ) (Short.Pay X w)) :=
  Spin.draw (fun h => Spin.draw (sample ok free s Λ policy h))

def after (ok : N.Valid x) (free : Disjoint N.used X)
    (s : Setting (Fintype.card G) m X.card w 1 L) (Λ : ℕ)
    (eq : N.holes.card = m) (policy : Policy x X (Scale.quota (Fintype.card G) m L) (time w)) :
    Spin (Progress N x (m ⌈/⌉ L) (L*Λ) (Short.Pay X w)) := by
  subst m
  exact play ok free s Λ policy

theorem after_mass (ok : N.Valid x) (free : Disjoint N.used X)
    (s : Setting (Fintype.card G) m X.card w 1 L) (large : w^100 ≤ Λ)
    (eq : N.holes.card = m) (policy : Policy x X (Scale.quota (Fintype.card G) m L) (time w)) :
    policy.rate (moment 256 w) (Scale.load 1 w (Scale.quota (Fintype.card G) m L)) (ratio 1 w) N ≤
      (after ok free s Λ eq policy).mass := by
  subst m
  simp only [after,play,Spin.draw,Policy.rate]
  exact Samples.mono (fun h => Samples.mono (sample_mass ok free s large policy h))

end ShortWalk

def short (ok : M.Valid x) (free : Disjoint M.used X) (s : Short.Size M X w L) (Λ : ℕ) :
    Spin (Outcome M x w (M.holes.card ⌈/⌉ L) (L*Λ) (Short.Pay X w)) :=
  haveI : Nonempty ↥X := (card_pos.mp s.range.nonempty).to_subtype
  let policy := (policy_exists x X (Short.Count M L) (time w)).some
  prepare ok s.range.mp w (fun _ path =>
    ShortWalk.after (path.valid ok) (by rwa [path.same]) s Λ (path.holes ok) policy)

theorem short_probability [Fintype I] (ok : M.Valid x) (free : Disjoint M.used X)
    (s : Short.Size M X w L) (large : w^100 ≤ Λ) (good : GoodPool x X (Short.Count M L)) :
    1/64 ≤ (short ok free s Λ).mass := by
  have : Nonempty ↥X := (card_pos.mp s.range.nonempty).to_subtype
  let policy := (policy_exists x X (Short.Count M L) (time w)).some
  obtain ⟨E,exc,thin⟩ := good
  apply (show (1:ℝ)/64 ≤ 105/512 by norm_num).trans
  apply (policy.success ok free (s.range.conditions exc thin)).trans
  unfold short prepare
  dsimp only
  apply flips_mass
  intro N path
  exact ShortWalk.after_mass (path.valid ok) (by rwa [path.same]) s large (path.holes ok) policy

end ModularGame.Operational
