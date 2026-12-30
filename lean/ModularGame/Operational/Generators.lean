import ModularGame.Operational.Flow

/-!
# Unfiltered generator trials at the reserve parameters
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Scale Smooth Matching Flow.Split Long

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] {M N : Matching I G} {x : I → G}
  {X Y Z : Finset I} {w L Λ d : ℕ} {D : Finset G}

namespace Generating

def after (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L)
    (N : Matching I G) (path : Shuffled x M (Few.steps M.holes.card w) N) :
    Spin (Progress N x (M.holes.card ⌈/⌉ L) (L*Λ) (Routed.Pay X Y Z w)) :=
  haveI : Nonempty ↥X := (card_pos.mp u.setting.range.nonempty).to_subtype
  let ext := (extension (path.valid s.ok)).choose_spec
  have mp : 0 < N.holes.card := by rw [path.holes s.ok]; exact u.setting.range.mp
  play (Q:=Scale.quota (Fintype.card G) M.holes.card L) (B:=w^6) mp (L*Λ) (time w)
    (Routed.copies a.copies).some (s.mixed path) ext
    (by rw [(path.valid s.ok).card_vacant]; exact Nat.mul_pos mp u.setting.range.qp)
    (pow_pos u.wp _) (Nat.mul_pos u.rp (pow_pos u.wp _))

omit [Nonempty I] in
theorem continuation [Nonempty ↥X] (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L) (good : GoodPool x X d)
    (N : Matching I G) (path : Shuffled x M (Few.steps M.holes.card w) N)
    (flat : ReadyAt x Z w M N) (σ : Equiv.Perm G) :
    let Q := Scale.quota (Fintype.card G) M.holes.card L
    let C := length (Fintype.card G) M.holes.card d L*w^10
    avg (fun h => avg (fun z : Draws ↥X (N.vacant x) Q (time w) =>
      flag (¬ Robust σ (values x X) D (w^6) C
        (Few.spectral M.holes.card w) (Scale.load 1 w Q) h z))) ≤ 3/4 := by
  have eq := (path.valid s.ok).card_vacant.trans (path.holes s.ok)
  obtain ⟨E,spread,thin⟩ := good.spread u.big u.lo (u.above.trans u.setting.range.qn)
  have setting : Setting (Fintype.card G) M.holes.card (Fintype.card ↥X) w 1 L := by
    rw [Fintype.card_coe]
    exact u.setting
  obtain ⟨μ,tests,scheme,small⟩ := Long.scheme a.live u.big u.dp u.above a.large a.seed
  have tr := Long.trial setting u.lower u.lo u.seed_large u.above
  exact robust_tail scheme small s.injective σ (scaled_rows spread thin σ)
    flat.1.2 (by rw [eq]; exact tr)

theorem after_mass (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L) (good : GoodPool x X d)
    (N : Matching I G) (path : Shuffled x M (Few.steps M.holes.card w) N)
    (flat : ReadyAt x Z w M N) : 9/256 ≤ (after s u a N path).mass := by
  have : Nonempty ↥X := (card_pos.mp u.setting.range.nonempty).to_subtype
  unfold after
  dsimp only
  apply play_mass _ _ _ _ _ _ _ _ (A:=Few.spectral M.holes.card w)
    (by rw [path.holes s.ok]; exact u.flow_capacity)
    (local_setup u (path.holes s.ok) flat) u.price
  · exact continuation s u a good N path flat _
  · rw [(path.valid s.ok).card_vacant,path.holes s.ok]
    exact rounds_room u.seed_large u.above

end Generating

def flow (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L) :
    Spin (Outcome M x w (M.holes.card ⌈/⌉ L) (L*Λ) (Routed.Pay X Y Z w)) :=
  prepare s.ok u.setting.range.mp w (Generating.after s u a)

theorem flow_probability (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L) (good : GoodPool x X d) :
    1/64 ≤ (flow s u a).mass :=
  prepare_mass s.ok u.setting.range.mp w (Generating.after s u a)
    (Generating.after_mass s u a good) (preparation_tail s.ok u)

end ModularGame.Operational
