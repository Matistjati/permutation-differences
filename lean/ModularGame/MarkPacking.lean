import ModularGame.MarkAxes

/-!
# Endpoint packing with marks

The resource graph may include extra conflicts. It depends only
on the candidates. Conflicts involving paired holes depend on the
chosen reflection and are counted separately.
-/
open Finset
noncomputable section
namespace ModularGame.Marks
open Endpoints

variable {G J : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {E H S A : Finset G} {L : G → Finset G} {b B r d c k : ℕ} {h : G}
  {C X : Finset (G×G)} {V : Finset J} {R : J → Finset G}

structure Result (E H : Finset G) (L : G → Finset G) (C : Finset (G×G))
    (r : ℕ) (h : G) (S : Finset G) : Prop where
  scan : Scan (graph E H L C h) (remain E H L h) S
  sub : S ⊆ E
  holes : ∀ w ∈ S, h-w ∈ H
  inj : Set.InjOn (fun w => h-w) ↑S
  clear : (↑S : Set G).Pairwise (fun a b => (a,b) ∉ C)
  safe : ∀ a ∈ S, ∀ b ∈ S, h-b ∉ L a
  size : E.card * H.card ≤ 512 * Fintype.card G * (1+8*r) * S.card

theorem on_axis (ep : 0 < E.card) (hp : 0 < H.card) (sym : Mirror C)
    (axis : h ∈ good E H L C r) : ∃ S, Result E H L C r h S := by
  let A := remain E H L h
  let Y := graph E H L C h
  have pos := positive ep hp axis
  have zle : takeSize A Y ≤ A.card := width_le pos _
  have subPos := card_pos.mpr (powersetCard_nonempty.mpr zle)
  have enough := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 3) subPos)
    (prefix_probability A Y pos)
  obtain ⟨P,pre⟩ := card_pos.mp (Nat.pos_of_mul_pos_left enough)
  have sub : P ⊆ A := (mem_powersetCard.mp (mem_filter.mp pre).1).1
  obtain ⟨T,run⟩ := scan_exists Y P
  obtain ⟨S,keep,scan⟩ := run.more A
  rw [union_eq_left.mpr sub] at scan
  obtain ⟨inside,holes,inj,clear,avoid⟩ := safe scan sym
  exact ⟨S,scan,inside,holes,inj,clear,avoid,
    (packed_size ep hp axis pre run).trans (Nat.mul_le_mul_left _ (card_le_card keep))⟩

theorem pack (ep : 0 < E.card) (hp : 0 < H.card) (rp : 0 < r)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum H χ‖^2 ≤ B)
    (small : ∀ w ∈ E, (L w).card ≤ b) (low : 4*b ≤ H.card)
    (sym : Mirror C) (cover : Covered E C X V R)
    (freq : ∀ v ∈ V, (R v).card ≤ d) (size : ∑ v ∈ V, (R v).card ≤ c * E.card)
    (extra : ∑ h, (edges X (eligible E H h)).card ≤ k)
    (budget : cost (Fintype.card G) H.card E.card B d c k b ≤
      Fintype.card G * (r*(E.card*H.card))) :
    E.card*H.card ≤ 2*((E ×ˢ H).filter (fun p => p.1 + p.2 ∈ good E H L C r)).card ∧
    ∃ h S, Result E H L C r h S := by
  have rate := Nat.le_of_mul_le_mul_left
    ((graph_bound flat small cover freq size extra).trans budget) Fintype.card_pos
  have count := draws small low rp rate
  have pos := lt_of_lt_of_le (Nat.mul_pos ep hp) count
  obtain ⟨p,hp'⟩ := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  have axis : p.1 + p.2 ∈ good E H L C r := (mem_filter.mp hp').2
  exact ⟨count,_,on_axis ep hp sym axis⟩

end ModularGame.Marks
