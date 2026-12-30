import ModularGame.Fourier
import ModularGame.Differences

/-!
# Resource and pair conflicts in the endpoint packing lemma

Each resource contributes a clique. Extra conflicts can be bounded
directly by their total simultaneous eligibility or by the overlap
estimate. Every count uses ordered pairs, with a symmetric conflict
graph for the greedy scan.
-/
open Finset
noncomputable section
namespace ModularGame.Endpoints
variable {G J : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {E H U : Finset G} {C X : Finset (G×G)} {V : Finset J} {R : J → Finset G}
  {B d c k r Δ : ℕ}

def Covered (E : Finset G) (C X : Finset (G×G)) (V : Finset J) (R : J → Finset G) :=
  ∀ a ∈ E, ∀ b ∈ E, (a,b) ∈ C → (a,b) ∈ X ∨ ∃ v ∈ V, a ∈ R v ∧ b ∈ R v

omit [Fintype G] in
theorem clique_cover (cover : Covered E C X V R) (U : Finset G) (h : G) :
    (edges C (eligible E U h)).card ≤
      (edges X (eligible E U h)).card + ∑ v ∈ V, (eligible (R v) U h).card^2 := by
  let A := eligible E U h
  let W (v : J) := eligible (R v) U h
  have sub : edges C A ⊆ edges X A ∪ V.biUnion (fun v => W v ×ˢ W v) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨edge,both⟩ := mem_inter.mp hab
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp both
    obtain ⟨ae,au⟩ := mem_eligible.mp ha
    obtain ⟨be,bu⟩ := mem_eligible.mp hb
    rcases cover _ ae _ be edge with hit | ⟨v,hv,av,bv⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨hit,both⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,
        mem_product.mpr ⟨mem_eligible.mpr ⟨av,au⟩,mem_eligible.mpr ⟨bv,bu⟩⟩⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  simpa only [W,card_product,sq] using card_biUnion_le (s:=V) (t:=fun v => W v ×ˢ W v)

theorem simultaneous_pair (sub : U ⊆ H) (a b : G) (E : Finset G) :
    (univ.filter (fun h => (a,b) ∈ (eligible E U h).offDiag)).card ≤
      Mixing.overlap H (a-b) := by
  apply card_le_card_of_injOn (fun h => h-b)
  · intro h hh
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_filter.mp hh).2
    exact mem_inter.mpr ⟨sub (mem_eligible.mp hb).2,
      mem_image.mpr ⟨h-a,sub (mem_eligible.mp ha).2,by abel_nf⟩⟩
  · intro x _ y _ e
    exact sub_left_inj.mp e

theorem extra_pairs (sub : U ⊆ H) (dif : ∀ z ≠ 0, Mixing.overlap H z ≤ Δ)
    (X : Finset (G×G)) (E : Finset G) :
    ∑ h, (edges X (eligible E U h)).card ≤ (edges X E).card * Δ := by
  have eq (h : G) : (edges X (eligible E U h)).card =
      ∑ e ∈ edges X E, if e ∈ (eligible E U h).offDiag then 1 else 0 :=
    edge_sum X (filter_subset _ _)
  simp only [eq]
  rw [sum_comm]
  apply le_trans (b:=∑ _ ∈ edges X E, Δ)
  · apply sum_le_sum
    intro e he
    rw [sum_boole,Nat.cast_id]
    have ne := (mem_offDiag.mp (mem_inter.mp he).2).2.2
    exact (simultaneous_pair sub e.1 e.2 E).trans (dif _ (sub_ne_zero.mpr ne))
  · rw [sum_const,smul_eq_mul]

theorem resource_sum (sub : U ⊆ H) (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ B)
    (freq : ∀ v ∈ V, (R v).card ≤ d) (size : ∑ v ∈ V, (R v).card ≤ c * E.card) :
    Fintype.card G * (∑ h, ∑ v ∈ V, (eligible (R v) U h).card^2) ≤
      (d * H.card^2 + B * Fintype.card G) * (c * E.card) := by
  rw [sum_comm,mul_sum]
  apply le_trans _ (Nat.mul_le_mul_left _ size)
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  apply (second_moment flat sub (R v)).trans
  have h := Nat.mul_le_mul_right (H.card^2) (Nat.mul_le_mul_right (R v).card (freq v hv))
  linarith

def allowance (n m e B d c k : ℕ) := n*k + (d*m^2 + B*n)*(c*e)

theorem global (sub : U ⊆ H) (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ B)
    (cover : Covered E C X V R) (freq : ∀ v ∈ V, (R v).card ≤ d)
    (size : ∑ v ∈ V, (R v).card ≤ c * E.card)
    (extra : ∑ h, (edges X (eligible E U h)).card ≤ k) :
    Fintype.card G * (∑ h, (edges C (eligible E U h)).card) ≤
      allowance (Fintype.card G) H.card E.card B d c k := by
  apply (Nat.mul_le_mul_left _ (sum_le_sum (fun h _ => clique_cover cover U h))).trans
  rw [sum_add_distrib,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ extra) (resource_sum sub flat freq size)

/-- All constants are explicit. The parameter r is any positive integer
large enough to cover the displayed global allowance. -/
theorem pack_resources (ep : 0 < E.card) (up : 0 < U.card) (rp : 0 < r)
    (sub : U ⊆ H) (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ B)
    (mirror : Mirror C) (cover : Covered E C X V R)
    (freq : ∀ v ∈ V, (R v).card ≤ d) (size : ∑ v ∈ V, (R v).card ≤ c * E.card)
    (extra : ∑ h, (edges X (eligible E U h)).card ≤ k)
    (budget : allowance (Fintype.card G) H.card E.card B d c k ≤
      Fintype.card G * (r * (E.card*U.card))) :
    E.card * U.card ≤ 2 * ((E ×ˢ U).filter (fun p => p.1 + p.2 ∈ axes E U C r)).card ∧
    ∃ (h : G) (S : Finset G), Scan C (eligible E U h) S ∧ S ⊆ E ∧
      (∀ w ∈ S, h-w ∈ U) ∧ Set.InjOn (fun w => h-w) ↑S ∧
      (↑S : Set G).Pairwise (fun a b => (a,b) ∉ C) ∧
      E.card * U.card ≤ 256 * Fintype.card G * (1+4*r) * S.card := by
  have rate := Nat.le_of_mul_le_mul_left
    ((global sub flat cover freq size extra).trans budget) Fintype.card_pos
  exact ⟨axes_draws E U C rp rate,pack ep up rp mirror rate⟩

end ModularGame.Endpoints
