import ModularGame.Long.Tables

/-!
# Generator trials with random preparation

The law is defined for all first-label pools satisfying the
combinatorial size and disjointness conditions. The spectral
hypothesis is needed only for its lower probability bound.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Scale Matching Flow.Split

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] {M N : Matching I G} {x : I → G} {X Y Z : Finset I}
  {m a z d w L Λ : ℕ} {D : Finset G}

structure Generators (x : I → G) (Y : Finset I) (D : Finset G) (m d w L : ℕ) : Prop where
  live : D.Nonempty
  large : Scale.quota (Fintype.card G) m L ≤ (Flow.reach D).card
  seed : d ≤ 2*(Flow.ball D w).card
  copies : ∀ g ∈ D, (m ⌈/⌉ L)*(4*(length (Fintype.card G) m d L*w^10)) ≤ freq Y x g

namespace Routed

abbrev Pay (X Y Z : Finset I) (w : ℕ) := ticket X Z (fun _ : Unit => Y) (time w)

def after (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L)
    (N : Matching I G) (trace : Shuffled x M (Few.steps M.holes.card w) N)
    (flat : ReadyAt x Z w M N) :
    Spin (Progress N x (M.holes.card ⌈/⌉ L) (L*Λ) (Pay X Y Z w)) :=
  haveI : Nonempty ↥X := (card_pos.mp u.setting.range.nonempty).to_subtype
  let ext := (extension (trace.valid s.ok)).choose_spec
  relax (play (B:=w^6) (A:=Few.spectral M.holes.card w) (j:=time w)
    (Q:=Scale.quota (Fintype.card G) M.holes.card L) (copies a.copies).some (s.mixed trace) ext
    (by rw [trace.holes s.ok]; exact u.flow_capacity)
    (local_setup u (trace.holes s.ok) flat)) u.price

omit [Nonempty I] in
theorem continuation [Nonempty ↥X] (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L) (good : GoodPool x X d)
    (N : Matching I G) (trace : Shuffled x M (Few.steps M.holes.card w) N)
    (flat : ReadyAt x Z w M N) (σ : Equiv.Perm G) :
    let Q := Scale.quota (Fintype.card G) M.holes.card L
    let C := length (Fintype.card G) M.holes.card d L*w^10
    avg (fun h => avg (fun z : Draws ↥X (N.vacant x) Q (time w) =>
      flag (¬ FlowReady σ (values x X) D (w^6) C
        (Few.spectral M.holes.card w) (Scale.load 1 w Q) h z))) ≤ 1/2 := by
  have eq := (trace.valid s.ok).card_vacant.trans (trace.holes s.ok)
  obtain ⟨E,spread,thin⟩ := good.spread u.big u.lo (u.above.trans u.setting.range.qn)
  have setting : Setting (Fintype.card G) (N.vacant x).card (Fintype.card ↥X) w 1 L := by
    rw [eq,Fintype.card_coe]
    exact u.setting
  have claim := flow_continuations (D:=D) (U:=N.vacant x) setting
    u.lower u.lo s.injective spread (by rw [eq]; exact flat.1.2) thin u.seed_large
    (by rw [eq]; exact u.above) a.live (by rw [eq]; exact a.large) a.seed σ
  rw [← eq]
  exact claim

theorem after_prob (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L) (good : GoodPool x X d)
    (N : Matching I G) (trace : Shuffled x M (Few.steps M.holes.card w) N)
    (flat : ReadyAt x Z w M N) : 9/256 ≤ (after s u a N trace flat).mass := by
  have : Nonempty ↥X := (card_pos.mp u.setting.range.nonempty).to_subtype
  apply (show (9:ℝ)/256 ≤ 9/128 by norm_num).trans
  unfold after relax Spin.refine
  dsimp only
  apply flow_batch
  exact continuation s u a good N trace flat _

end Routed

def flowRun (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L) :
    Spin (Outcome M x w (M.holes.card ⌈/⌉ L) (L*Λ) (Routed.Pay X Y Z w)) :=
  prepared s.ok u.setting.range.mp w (Routed.after s u a)

theorem flowRun_probability (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Generators x Y D M.holes.card d w L) (good : GoodPool x X d) :
    1/64 ≤ (flowRun s u a).mass :=
  prepared_lower s.ok u.setting.range.mp (Routed.after s u a)
    (Routed.after_prob s u a good) (preparation_tail s.ok u)

end ModularGame.Long
