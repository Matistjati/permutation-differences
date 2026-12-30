import ModularGame.Operational.Close
import ModularGame.Long.Cull

/-!
# Operational final draws for an arbitrary series of walks

Filter out the forbidden sites, draw a final occurrence per walk,
and keep one representative per endpoint. The law below requires
only valid routes and available occurrences. Visit energies, tag
loads and flatness enter solely in its probability bound.
-/
open Finset
noncomputable section
namespace ModularGame.Operational.Finale
open Long Samples Virtual

variable {G I J V : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] [DecidableEq J] [Fintype J] [DecidableEq V]
  {M : Matching I G} {x : I → G} {σ : Equiv.Perm G} {h : G}
  {X Y : Finset I} {Z : Finset G} {ℓ D : ℕ} {pay : Finset I → Prop}
  {f : ↥Z → I} {P : Series I G J V ℓ} {t : Params} {z : Append.Draw J Z}

def offers [Nonempty J] (run : P.Realizable M x σ h X Y f pay) (z : Append.Draw J Z) :
    let E := Append.support (Append.endpoint P.base z)
    Factory M x h (X ∪ Y) ℓ pay E (P.marking M x σ h ∘ P.rep z)
      (sharing E (P.rep z) (P.allTags z) (clash P.seen)) := by
  intro E k A result S sub size
  have cmp := (compatible (P.rep_ok z) result).subset sub
  let chosen := run.sound.assigned run.last run.dis run.clear cmp size
  refine ⟨chosen.choose,chosen.choose_spec.1,?_⟩
  obtain ⟨color,assigned⟩ := chosen.choose_spec.2
  intro w hw
  exact ⟨_,run.pays (P.rep z w) (color ⟨w,hw⟩) (z (P.rep z w)),(assigned ⟨w,hw⟩).1⟩

def last [Nonempty J] (mp : 0 < M.holes.card) (D : ℕ)
    (run : P.Realizable M x σ h X Y f pay) (z : Append.Draw J Z) :
    Spin (Progress M x ℓ D pay) :=
  let E := Append.support (Append.endpoint P.base z)
  Spin.test (0 < E.card) fun ep =>
    sweep ep mp (closeScan run.ok mp D
      (sharing_mirror E (P.rep z) (P.allTags z) (clash_symm P.seen)) (offers run z))

variable [Fintype V]

theorem last_mass [Nonempty J] (mp : 0 < M.holes.card)
    (run : P.Realizable M x σ h X Y f pay) (ready : P.Ready t M.holes Z)
    (setup : Setup t M.holes Z ℓ) (price : t.price ≤ D)
    (app : Appended M.holes Z P.base (clash P.seen) t.B t.K t.d z) :
    3/8 ≤ (last mp D run z).mass := by
  obtain ⟨ep,cov,prob⟩ := ready.pack setup run.ok σ h app
  apply prob.trans
  unfold last
  dsimp only
  rw [Spin.test,dite_eq_left ep]
  apply closeScan_mass
  intro k S result
  have large := lower_gain Fintype.card_pos setup.bud.enough cov result.size
  obtain ⟨T,sub,sz,enough⟩ := limit_size S setup.limit large
  apply (Nat.mul_le_mul_left 2 enough).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul price (le_min sz (card_le_card sub))

def play (mp : 0 < M.holes.card) (D : ℕ) (run : P.Realizable M x σ h X Y f pay) :
    Spin (Progress M x ℓ D pay) :=
  Spin.test (0 < Fintype.card J ∧ 0 < Z.card) fun pos =>
    haveI : Nonempty J := Fintype.card_pos_iff.mp pos.1
    haveI : Nonempty ↥Z := (card_pos.mp pos.2).to_subtype
    Spin.draw (last mp D run)

theorem play_mass (mp : 0 < M.holes.card)
    (run : P.Realizable M x σ h X Y f pay) (ready : P.Ready t M.holes Z)
    (setup : Setup t M.holes Z ℓ) (price : t.price ≤ D) :
    9/64 ≤ (play mp D run).mass := by
  have jp := ready.jp setup
  have : Nonempty J := Fintype.card_pos_iff.mp jp
  have : Nonempty ↥Z := (card_pos.mp setup.zp).to_subtype
  rw [play,Spin.test,dite_eq_left (And.intro jp setup.zp)]
  rw [show (9:ℝ)/64 = 3/8*(1-5/8) by norm_num]
  exact Spin.lower (last mp D run) (by norm_num)
    (fun _ app => last_mass mp run ready setup price app) (ready.tail setup)

def batch (mp : 0 < M.holes.card) (D : ℕ) (a : P.Inputs M x σ h X Y f pay) :
    Spin (Progress M x ℓ D pay) :=
  play mp D a.cull

theorem batch_mass (mp : 0 < M.holes.card)
    (a : P.Inputs M x σ h X Y f pay) (b : P.Enough t M.holes Z)
    (setup : Setup t M.holes Z ℓ) (price : t.price ≤ D) :
    9/64 ≤ (batch mp D a).mass :=
  play_mass mp a.cull (b.cull _ (Series.forbidden_size a.ok σ h)) setup price

end ModularGame.Operational.Finale
