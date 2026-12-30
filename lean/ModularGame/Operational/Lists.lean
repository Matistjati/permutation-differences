import ModularGame.Operational.Finale
import ModularGame.Operational.Prepare
import ModularGame.Long.ListRun

/-!
# List trials on all prepared matchings

A destination is excluded if it has no owner or its owner's label
has the wrong projection. No exceptional set needs to be guessed.
All surviving records proceed to the unrestricted final draws.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Operational
open Samples Scale Smooth Matching Flow.Split Long ListWalk

variable {I G H β : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] [AddCommGroup H] [DecidableEq β] [Fintype β]
  {M N : Matching I G} {x : I → G} {X Y Z : Finset I}
  {d w L Λ e r : ℕ} {φ : G →+ H} {c : H} {B : β → Finset I} {g : β → ℕ → I}

namespace Lists

def exclude (M : Matching I G) (x : I → G) (σ : Equiv.Perm G) (φ : G →+ H) (c : H) :=
  M.vacant x ∪ univ.filter (fun v => φ v ≠ φ (σ.symm v) + c)

omit [DecidableEq I] [Nonempty I] [DecidableEq β] [Fintype β] in
theorem excluded {σ : Equiv.Perm G} (q : QuotientData M x X g r e φ c)
    (ok : N.Valid x) (same : N.used=M.used) (ext : Extends N x σ) :
    (exclude N x σ φ c).card ≤ N.holes.card + e ∧
      Cosets (exclude N x σ φ c) σ (values x X) (project x g) r φ c := by
  obtain ⟨W,sub,small,away⟩ := q.exceptions N ok same _ ext
  refine ⟨(card_le_card ?_).trans small,fun i => q.starts i.val i.property,?_,q.lists⟩
  · intro v hv
    rcases mem_union.mp hv with free|wrong
    · exact sub free
    exact of_not_not fun h => (mem_filter.mp wrong).2 (away v h)
  intro v hv
  exact of_not_not fun neq => hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,neq⟩))

variable {W : Finset G} {σ : Equiv.Perm G} {Q j ℓ D : ℕ}
  {A K : ℝ} {t : Params} [Nonempty β] [Nonempty ↥X]

def play (mp : 0 < M.holes.card) (D Q j ℓ : ℕ)
    (a : ListWalk.Lists Y B g r) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (sub : M.vacant x ⊆ W) : Spin (Progress M x ℓ D (ticket X Z B j)) :=
  Spin.draw (fun u : G × BatchDraws ↥X β (M.vacant x) Q j r =>
    Finale.batch mp D (a.inputs s ext sub u.1 u.2 ℓ))

theorem play_mass (mp : 0 < M.holes.card)
    (a : ListWalk.Lists Y B g r) (s : Supply M x X Y Z) (ext : Extends M x σ)
    (sub : M.vacant x ⊆ W)
    (room : ListWalk.Capacity t M.holes.card (Fintype.card G) X.card (Z.image x).card Q j r A K)
    (setup : Setup t M.holes (Z.image x) ℓ) (price : t.price ≤ D)
    (chance : avg (fun h => avg (fun z : BatchDraws ↥X β (M.vacant x) Q j r =>
      flag (¬ ListWalk.Ready W σ (values x X) (project x g) A K t.d h z))) ≤ 3/4) :
    9/256 ≤ (play mp D Q j ℓ a s ext sub).mass := by
  have line : avg (fun u : G × BatchDraws ↥X β (M.vacant x) Q j r =>
      flag (¬ ListWalk.Ready W σ (values x X) (project x g) A K t.d u.1 u.2)) ≤ 3/4 := by
    rw [Samples.product]
    exact chance
  rw [show (9:ℝ)/256 = 9/64*(1-3/4) by norm_num]
  apply Spin.lower _ (by norm_num) _ line
  intro u ready
  exact Finale.batch_mass mp _
    (ready.series (by rwa [s.ok.card_vacant]) M.holes (s.ok.card_vacant).symm B ℓ) setup price

end Lists

namespace Lists

def after (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : ListWalk.Lists Y B g (Span M d L)) (φ : G →+ H) (c : H)
    (stats : ListRange M.holes.card (Fintype.card G) d (Fintype.card β) e w L)
    (N : Matching I G) (path : Shuffled x M (Few.steps M.holes.card w) N) :
    Spin (Progress N x (M.holes.card ⌈/⌉ L) (L*Λ) (ticket X Z B (time w))) :=
  haveI : Nonempty ↥X := (card_pos.mp u.setting.range.nonempty).to_subtype
  haveI : Nonempty β := Fintype.card_pos_iff.mp (u.setting.range.mp.trans_le stats.many)
  let ext := (extension (path.valid s.ok)).choose_spec
  play (W:=exclude N x (extension (path.valid s.ok)).choose φ c) (by rw [path.holes s.ok]; exact u.setting.range.mp)
    (L*Λ) (Scale.quota (Fintype.card G) M.holes.card L) (time w) (M.holes.card ⌈/⌉ L)
    a (s.mixed path) ext subset_union_left

theorem after_mass (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : ListWalk.Lists Y B g (Span M d L)) (q : QuotientData M x X g (Span M d L) e φ c)
    (stats : ListRange M.holes.card (Fintype.card G) d (Fintype.card β) e w L)
    (good : GoodPool x X d) (N : Matching I G)
    (path : Shuffled x M (Few.steps M.holes.card w) N) (flat : ReadyAt x Z w M N) :
    9/256 ≤ (after s u a φ c stats N path).mass := by
  have : Nonempty ↥X := (card_pos.mp u.setting.range.nonempty).to_subtype
  have : Nonempty β := Fintype.card_pos_iff.mp (u.setting.range.mp.trans_le stats.many)
  let ext := (extension (path.valid s.ok)).choose_spec
  obtain ⟨le,cosets⟩ := excluded q (path.valid s.ok) path.same ext
  have size := le.trans_eq (congrArg (· + e) (path.holes s.ok))
  obtain ⟨E,spread,thin⟩ := good.spread u.big u.lo (u.above.trans u.setting.range.qn)
  unfold after
  dsimp only
  apply play_mass _ _ _ _ _ (A:=Few.spectral M.holes.card w) (K:=(w:ℝ)/d)
    (by rw [path.holes s.ok]; exact u.list_capacity)
    (local_setup u (path.holes s.ok) flat) u.price
  apply quotient_continuations cosets
  · rw [(path.valid s.ok).card_vacant,path.holes s.ok,Fintype.card_coe]
    exact u.trial stats size
  · exact s.injective
  · intro v
    rw [le_div_iff₀ (Nat.cast_pos.mpr u.dp)]
    exact scaled_rows spread thin _ v
  · exact flat.1.2
  exact Nat.cast_nonneg _

end Lists

def lists (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : ListWalk.Lists Y B g (Span M d L)) (φ : G →+ H) (c : H)
    (stats : ListRange M.holes.card (Fintype.card G) d (Fintype.card β) e w L) :
    Spin (Outcome M x w (M.holes.card ⌈/⌉ L) (L*Λ) (ticket X Z B (time w))) :=
  prepare s.ok u.setting.range.mp w (Lists.after s u a φ c stats)

theorem lists_probability (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : ListWalk.Lists Y B g (Span M d L)) (q : QuotientData M x X g (Span M d L) e φ c)
    (stats : ListRange M.holes.card (Fintype.card G) d (Fintype.card β) e w L)
    (good : GoodPool x X d) : 1/64 ≤ (lists s u a φ c stats).mass :=
  prepare_mass s.ok u.setting.range.mp w (Lists.after s u a φ c stats)
    (Lists.after_mass s u a q stats good) (preparation_tail s.ok u)

end ModularGame.Operational
