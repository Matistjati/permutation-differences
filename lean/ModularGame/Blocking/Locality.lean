import ModularGame.Blocking.Levels

/-!
# Locality of a phase

Expanding the sink is unnecessary. Any expanded unused output
has an earlier expanded input. Its input, when unsupplied, must
come from a used destination, since the output of an unused gate
has a direct residual exit.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f : Arc G → ℕ} {k : ℕ} {q : G}

namespace Data
def label (N : Data G) (f : Arc G → ℕ) := near N (N.residual f)
def distance (N : Data G) (f : Arc G → ℕ) := N.label f sink
def expanded (N : Data G) (f : Arc G → ℕ) (u : Vertex G) :=
  N.label f u < N.distance f

def zone (N : Data G) (f : Arc G → ℕ) :=
  N.supply ∪ N.used f ∪ ((N.used f ×ˢ N.D).image (fun z => N.σ.symm z.1+z.2))

theorem assigned (pos : 0 < f (gate q)) : q ∈ N.zone f :=
  mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,pos⟩))

theorem earlier {d : Dart G} (tight : Tight N (N.label f) d)
    (late : N.expanded f (N.toV d)) : N.expanded f (N.fromV d) := by
  unfold expanded at *
  unfold Tight at tight
  omega

theorem prev {v : Vertex G} (visit : N.expanded f v) (ne : v ≠ source) :
    ∃ d, N.residual f d ∧ Tight N (N.label f) d ∧ N.toV d=v := by
  have bound : N.distance f ≤ N.horizon+1 := near_le _ _ _
  unfold expanded at visit
  apply predecessor _ ne
  change N.label f v ≤ N.horizon
  omega
end Data

namespace Sound
variable (h : Sound N k f)
include h

theorem volume_zone : (N.zone f).card ≤ N.F*(2+N.D.card) := by
  have size := (card_union_le N.supply (N.used f)).trans (Nat.add_le_add N.reserve h.count)
  unfold Data.zone
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add size card_image_le).trans
  rw [card_product]
  have low := Nat.mul_le_mul_right N.D.card (h.count.trans h.value)
  linarith only [h.value,low]

theorem direct (unused : ¬0 < f (gate q)) :
    N.distance f ≤ N.label f (plus q)+1 := by
  have out : N.residual f (fwd (drain q)) :=
    ⟨by simp [fwd,drain,back],show f (drain q)<N.B by have := h.drain_le q; have := N.bp; omega⟩
  exact (near_dual N (N.residual f)).2 _ out

theorem input (visit : N.expanded f (minus q)) : q ∈ N.zone f := by
  obtain ⟨d,r,tight,eq⟩ := Data.prev visit (by simp [source,minus])
  rcases d with ⟨b,e⟩
  cases b <;> rcases e with _|v|v|v|⟨v,g⟩ <;>
    simp [Data.toV,head,tail,source,sink,plus,minus] at eq
  · subst v
    exact Data.assigned r.2
  · subst v
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,(h.store r).2⟩))
  · have step : N.label f (minus (N.σ.symm v+g)) = N.label f (plus v)+1 := tight
    have old : 0 < f (gate v) := by
      by_contra unused
      have := h.direct unused
      rw [eq] at step
      unfold Data.expanded at visit
      omega
    have hg : g ∈ N.D := by
      have pos : 0 < N.cap (link v g) := (h.store r).2
      by_contra off
      simp [Data.cap,Long.caps,link,off] at pos
    exact mem_union_right _ (mem_image.mpr
      ⟨(v,g),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,old⟩,hg⟩,eq⟩)

theorem output (visit : N.expanded f (plus q)) : q ∈ N.zone f := by
  obtain ⟨d,r,tight,eq⟩ := Data.prev visit (by simp [source,plus])
  rcases d with ⟨b,e⟩
  cases b <;> rcases e with _|v|v|v|⟨v,g⟩ <;>
    simp [Data.toV,head,tail,source,sink,plus,minus] at eq
  · subst v
    exact Data.assigned (lt_of_lt_of_le (show 0 < f (drain q) from r.2) (h.drain_le _))
  · subst v
    exact Data.assigned (lt_of_lt_of_le (show 0 < f (link q g) from r.2) (h.link_le _ _))
  · subst v
    exact h.input (Data.earlier tight visit)

end Sound
end ModularGame.Blocking
