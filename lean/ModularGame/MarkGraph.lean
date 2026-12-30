import ModularGame.MarkBound

/-!
# Packing graph for a fixed second reflection

Discard each endpoint marking its own partner. Add conflicts
in both directions between any two endpoints such that one
marks the partner selected for the other.
-/
open Finset
noncomputable section
namespace ModularGame.Marks
open Endpoints

variable {G J : Type*} [DecidableEq G] [AddCommGroup G]
  {E H S : Finset G} {L : G → Finset G} {b B r d c k : ℕ} {h : G}
  {C X : Finset (G×G)} {V : Finset J} {R : J → Finset G}

def graph (E H : Finset G) (L : G → Finset G) (C : Finset (G×G)) (h : G) :=
  C ∪ clash E H L h ∪ (clash E H L h).image Prod.swap

theorem mirror (sym : Mirror C) : Mirror (graph E H L C h) := by
  intro a b mem
  rcases mem_union.mp mem with old | rev
  · rcases mem_union.mp old with edge | mark
    · exact mem_union_left _ (mem_union_left _ (sym _ _ edge))
    exact mem_union_right _ (mem_image_of_mem Prod.swap mark)
  obtain ⟨p,hp,e⟩ := mem_image.mp rev
  have eq : p = (b,a) := by simpa using congrArg Prod.swap e
  exact mem_union_left _ (mem_union_right _ (eq ▸ hp))

theorem safe (run : Scan (graph E H L C h) (remain E H L h) S) (sym : Mirror C) :
    S ⊆ E ∧ (∀ w ∈ S, h-w ∈ H) ∧ Set.InjOn (fun w => h-w) ↑S ∧
      (↑S : Set G).Pairwise (fun a b => (a,b) ∉ C) ∧
      ∀ a ∈ S, ∀ b ∈ S, h-b ∉ L a := by
  have clean := run.clean (mirror sym)
  have old : S ⊆ eligible E H h := run.sub.trans sdiff_subset
  refine ⟨fun _ hw => (mem_eligible.mp (old hw)).1,fun _ hw => (mem_eligible.mp (old hw)).2,
    fun _ _ _ _ eq => sub_right_inj.mp eq,?_,?_⟩
  · exact fun _ ha _ hb ne edge => clean ha hb ne (mem_union_left _ (mem_union_left _ edge))
  intro a ha b hb hit
  by_cases eq : a = b
  · subst b
    exact (mem_remain.mp (run.sub ha)).2.2 hit
  exact clean ha hb eq (mem_union_left _ (mem_union_right _
    (mem_filter.mpr ⟨mem_product.mpr ⟨old ha,old hb⟩,hit⟩)))

theorem graph_count (E H : Finset G) (L : G → Finset G) (C : Finset (G×G)) (h : G) :
    (edges (graph E H L C h) (remain E H L h)).card ≤
      (edges C (eligible E H h)).card + 2*(clash E H L h).card := by
  let D := clash E H L h
  let A := edges C (eligible E H h)
  have sub : edges (graph E H L C h) (remain E H L h) ⊆ A ∪ D ∪ D.image Prod.swap := by
    intro p hp
    obtain ⟨mem,pair⟩ := mem_inter.mp hp
    rcases mem_union.mp mem with old | rev
    · apply mem_union_left
      rcases mem_union.mp old with edge | hit
      · exact mem_union_left _ (mem_inter.mpr ⟨edge,offDiag_mono sdiff_subset pair⟩)
      exact mem_union_right _ hit
    exact mem_union_right _ rev
  have le := (card_le_card sub).trans (card_union_le _ _)
  have img : (D.image Prod.swap).card ≤ D.card := card_image_le
  change _ ≤ A.card + 2*D.card
  have := card_union_le A D
  omega

variable [Fintype G]

def cost (n m e B d c k b : ℕ) :=
  allowance n m e B d c k + 2*(2*(e*m)*(e*b) + 4*B*n*e)

theorem graph_bound (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum H χ‖^2 ≤ B)
    (small : ∀ w ∈ E, (L w).card ≤ b) (cover : Covered E C X V R)
    (freq : ∀ v ∈ V, (R v).card ≤ d) (size : ∑ v ∈ V, (R v).card ≤ c * E.card)
    (extra : ∑ h, (edges X (eligible E H h)).card ≤ k) :
    Fintype.card G * (∑ h, (edges (graph E H L C h) (remain E H L h)).card) ≤
      cost (Fintype.card G) H.card E.card B d c k b := by
  have sum := sum_le_sum (s:=univ) (fun h _ => graph_count E H L C h)
  rw [sum_add_distrib,← mul_sum] at sum
  have old := Endpoints.global Subset.rfl flat cover freq size extra
  have marked := variance_bound flat small
  unfold cost
  linarith only [Nat.mul_le_mul_left (Fintype.card G) sum,old,marked]

end ModularGame.Marks
