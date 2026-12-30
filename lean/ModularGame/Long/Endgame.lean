import ModularGame.Long.Order

/-!
# Appending labels and realizing a batch

This file combines the two finite experiments into one actual
success law on matchings. The resulting success probability is
at least 9/64 after a sufficiently large family has been supplied.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Smooth

structure Params where
  N : ℕ
  A : ℕ
  b : ℕ
  B : ℕ
  c : ℕ
  d : ℕ
  p : ℕ
  L : ℕ
  K : ℕ

def Params.price (t : Params) := 2*(factor t.B t.c t.p*t.L)

variable {I G J V : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] [DecidableEq J] [Fintype J] [DecidableEq V] [Fintype V]
  {M : Matching I G} {x : I → G} {σ : Equiv.Perm G} {h : G}
  {X Y : Finset I} {Z H : Finset G} {ℓ : ℕ} {t : Params}
  {f : ↥Z → I} {P : Series I G J V ℓ} {pay : Finset I → Prop}

structure Setup (t : Params) (H Z : Finset G) (ℓ : ℕ) : Prop where
  bud : Budget (Fintype.card G) H.card t.N t.A t.b t.B t.c t.d t.p t.L
  limit : H.card ≤ t.L*ℓ
  flat : ∀ χ ≠ 0, ‖Endpoints.spectrum H χ‖^2 ≤ t.A
  zp : 0 < Z.card
  test : Append.limit H Z t.K
  tail : (Z.card:ℝ)*Real.exp (2*(t.N/(Z.card:ℝ))-t.d) ≤ 1/8

namespace Series

structure Ready (P : Series I G J V ℓ) (t : Params) (H Z : Finset G) : Prop where
  many : t.N ≤ 8*Fintype.card J
  bound : Fintype.card J ≤ t.N
  room : 4*(volume P.seen*t.K) ≤ Z.card*(t.p*(t.N*H.card))
  short : ∀ i, (P.seen i).card + 1 ≤ t.b
  cap : ∀ v, (crowd P.tags v).card ≤ t.d
  small : ∀ i, (P.tags i).card + 1 ≤ t.c
  terminal : quad (fun w => (Append.load P.base w:ℝ)) ≤ (t.B:ℝ)*Fintype.card J

variable {z : Append.Draw J Z}

omit [Nonempty I] [DecidableEq I] [Fintype V] [DecidableEq J] in
theorem Ready.jp (a : P.Ready t H Z) (s : Setup t H Z ℓ) : 0 < Fintype.card J :=
  Nat.pos_of_mul_pos_left (s.bud.many.trans_le a.many)

omit [Nonempty I] [DecidableEq I] [Fintype V] in
theorem Ready.tail [Nonempty ↥Z] (a : P.Ready t H Z) (s : Setup t H Z ℓ) :
    avg (fun z : Append.Draw J Z =>
      flag (¬ Appended H Z P.base (clash P.seen) t.B t.K t.d z)) ≤ 5/8 := by
  apply independent (a.jp s) a.terminal s.test (clash_ne _)
  apply le_trans _ s.tail
  have := a.bound
  gcongr

def rep [Nonempty J] (P : Series I G J V ℓ) (z : Append.Draw J Z) :=
  Function.invFun (Append.endpoint P.base z)

omit [Nonempty I] [DecidableEq I] [Fintype V] [DecidableEq V] [DecidableEq J] [Fintype G] in
theorem rep_ok [Nonempty J] (P : Series I G J V ℓ) (z : Append.Draw J Z)
    (w : G) (hw : w ∈ Append.support (Append.endpoint P.base z)) :
    Append.endpoint P.base z (P.rep z w) = w := by
  obtain ⟨i,_,e⟩ := mem_image.mp hw
  exact Function.invFun_eq ⟨i,e⟩

omit [Nonempty I] [DecidableEq I] in
theorem Ready.pack [Nonempty J] (a : P.Ready t M.holes Z) (s : Setup t M.holes Z ℓ)
    (ok : M.Valid x) (σ : Equiv.Perm G) (h : G)
    (app : Appended M.holes Z P.base (clash P.seen) t.B t.K t.d z) :
    let E := Append.support (Append.endpoint P.base z)
    0 < E.card ∧ t.N ≤ 32*(t.B+1)*E.card ∧ 3/8 ≤ packRate E M.holes
      (P.marking M x σ h ∘ P.rep z) (sharing E (P.rep z) (P.allTags z) (clash P.seen))
      (radius t.B t.c t.p) :=
  accounting s.bud s.flat
    (fun i => (marking_size ok P σ h i).trans (a.short i)) (tag_cap a.cap app.2.2)
    (tag_size a.small z) s.zp a.many a.bound a.room app (P.rep z) (P.rep_ok z)

def finish [Nonempty J] (a : P.Ready t M.holes Z) (s : Setup t M.holes Z ℓ)
    (run : P.Realizable M x σ h X Y f pay) (z : Append.Draw J Z)
    (app : Appended M.holes Z P.base (clash P.seen) t.B t.K t.d z) :
    Spin (Progress M x ℓ t.price pay) :=
  let b := a.pack s run.ok σ h app
  let ready := run.orders (P.rep_ok z) b.1 s.bud.free s.bud.enough b.2.1 s.limit t.c t.p
  Spin.scan b.1 s.bud.free ready (fun _ _ _ out => out.progress run.ok s.bud.free)

theorem finish_prob [Nonempty J] (a : P.Ready t M.holes Z) (s : Setup t M.holes Z ℓ)
    (run : P.Realizable M x σ h X Y f pay) (z : Append.Draw J Z)
    (app : Appended M.holes Z P.base (clash P.seen) t.B t.K t.d z) :
    3/8 ≤ (finish a s run z app).mass := by
  unfold finish
  dsimp only
  erw [Spin.scan_mass]
  exact (a.pack s run.ok σ h app).2.2

def play (a : P.Ready t M.holes Z) (s : Setup t M.holes Z ℓ)
    (run : P.Realizable M x σ h X Y f pay) : Spin (Progress M x ℓ t.price pay) :=
  haveI : Nonempty J := Fintype.card_pos_iff.mp (a.jp s)
  haveI : Nonempty ↥Z := (card_pos.mp s.zp).to_subtype
  Spin.draw (fun z : Append.Draw J Z =>
    Spin.test (Appended M.holes Z P.base (clash P.seen) t.B t.K t.d z) (finish a s run z))

theorem play_prob (a : P.Ready t M.holes Z) (s : Setup t M.holes Z ℓ)
    (run : P.Realizable M x σ h X Y f pay) :
    9/64 ≤ (play a s run).mass := by
  have : Nonempty J := Fintype.card_pos_iff.mp (a.jp s)
  have : Nonempty ↥Z := (card_pos.mp s.zp).to_subtype
  rw [show (9:ℝ)/64 = 3/8*(1-5/8) by norm_num]
  exact Spin.test_lower (finish a s run) (by norm_num) (finish_prob a s run) (a.tail s)

end Series
end ModularGame.Long
