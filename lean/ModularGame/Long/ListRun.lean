import ModularGame.Long.Tables

/-!
# List trials with random preparation

The exceptional set may be chosen for the current matching and
its completion, independently of the subsequent packets.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Scale Smooth Matching Flow.Split ListWalk

variable {I G H β : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] [AddCommGroup H] [DecidableEq β] [Fintype β]
  {M N : Matching I G} {x : I → G} {X Y Z : Finset I}
  {d w L Λ e r : ℕ} {φ : G →+ H} {c : H} {B : β → Finset I} {g : β → ℕ → I}

structure QuotientData (M : Matching I G) (x : I → G) (X : Finset I)
    (g : β → ℕ → I) (r e : ℕ) (φ : G →+ H) (c : H) : Prop where
  starts : ∀ i ∈ X, φ (x i) = c
  lists : ∀ b, Function.Injective (fun i : Fin (r+1) => offset φ c (x ∘ g b) i.val)
  exceptions : ∀ N : Matching I G, N.Valid x → N.used = M.used → ∀ σ, Extends N x σ →
    ∃ W : Finset G, N.vacant x ⊆ W ∧ W.card ≤ N.holes.card + e ∧
      ∀ v ∉ W, φ v = φ (σ.symm v) + c

namespace ListWalk

abbrev Span (M : Matching I G) (d L : ℕ) :=
  length (Fintype.card G) M.holes.card d L

def after (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Lists Y B g (Span M d L))
    (q : QuotientData M x X g (Span M d L) e φ c)
    (stats : ListRange M.holes.card (Fintype.card G) d (Fintype.card β) e w L)
    (N : Matching I G) (trace : Shuffled x M (Few.steps M.holes.card w) N)
    (flat : ReadyAt x Z w M N) :
    Spin (Progress N x (M.holes.card ⌈/⌉ L) (L*Λ) (ticket X Z B (time w))) :=
  haveI : Nonempty ↥X := (card_pos.mp u.setting.range.nonempty).to_subtype
  haveI : Nonempty β := Fintype.card_pos_iff.mp (u.setting.range.mp.trans_le stats.many)
  let ext := (extension (trace.valid s.ok)).choose_spec
  let W := q.exceptions N (trace.valid s.ok) trace.same _ ext
  relax (play (A:=Few.spectral M.holes.card w) (K:=(w:ℝ)/d) (j:=time w)
    (Q:=Scale.quota (Fintype.card G) M.holes.card L) a (s.mixed trace) ext W.choose_spec.1
    (by rw [trace.holes s.ok]; exact u.list_capacity)
    (local_setup u (trace.holes s.ok) flat)) u.price

theorem after_prob (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Lists Y B g (Span M d L))
    (q : QuotientData M x X g (Span M d L) e φ c)
    (stats : ListRange M.holes.card (Fintype.card G) d (Fintype.card β) e w L)
    (good : GoodPool x X d)
    (N : Matching I G) (trace : Shuffled x M (Few.steps M.holes.card w) N)
    (flat : ReadyAt x Z w M N) :
    9/256 ≤ (after s u a q stats N trace flat).mass := by
  have : Nonempty ↥X := (card_pos.mp u.setting.range.nonempty).to_subtype
  have : Nonempty β := Fintype.card_pos_iff.mp (u.setting.range.mp.trans_le stats.many)
  let ext := (extension (trace.valid s.ok)).choose_spec
  let W := q.exceptions N (trace.valid s.ok) trace.same _ ext
  have cosets : Cosets W.choose (extension (trace.valid s.ok)).choose
      (values x X) (project x g) (Span M d L) φ c :=
    ⟨fun i => q.starts i.val i.property,W.choose_spec.2.2,q.lists⟩
  have size := W.choose_spec.2.1.trans_eq (congrArg (· + e) (trace.holes s.ok))
  have trial := u.trial stats size
  obtain ⟨E,spread,thin⟩ := good.spread u.big u.lo (u.above.trans u.setting.range.qn)
  unfold after relax Spin.refine
  dsimp only
  apply list_batch _ _ _ _ _ _ cosets
  · rw (occs := .pos [1]) [trace.holes s.ok]
    exact trial
  · intro v
    rw [le_div_iff₀ (Nat.cast_pos.mpr u.dp)]
    exact scaled_rows spread thin _ v
  · exact flat.1.2
  exact Nat.cast_nonneg _

end ListWalk

def listRun (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Lists Y B g (Span M d L))
    (q : QuotientData M x X g (Span M d L) e φ c)
    (stats : ListRange M.holes.card (Fintype.card G) d (Fintype.card β) e w L) :
    Spin (Outcome M x w (M.holes.card ⌈/⌉ L) (L*Λ) (ticket X Z B (time w))) :=
  prepared s.ok u.setting.range.mp w (ListWalk.after s u a q stats)

theorem listRun_probability (s : Supply M x X Y Z) (u : Sizes M x X Z d w L Λ)
    (a : Lists Y B g (Span M d L))
    (q : QuotientData M x X g (Span M d L) e φ c)
    (stats : ListRange M.holes.card (Fintype.card G) d (Fintype.card β) e w L)
    (good : GoodPool x X d) :
    1/64 ≤ (listRun s u a q stats).mass :=
  prepared_lower s.ok u.setting.range.mp (ListWalk.after s u a q stats)
    (ListWalk.after_prob s u a q stats good) (preparation_tail s.ok u)

end ModularGame.Long
