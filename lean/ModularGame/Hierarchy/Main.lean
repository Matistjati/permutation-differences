import ModularGame.Hierarchy.Budget

/-!
# Frequent values in a finite abelian group

The exact finite retry process converges to success probability
one and a limiting expected charge bounded by 1024 n L (h+2)^6
for n < 2^h. The charge includes setup, scans, inspected blocks
and the final single insertions. The theorem uses the actual
ordered input counts and returns an ordered witness together
with an individual execution.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Hierarchy

variable {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {L h : ℕ} {Y H : Finset G} {x : I → G}

def Construction (x : I → G) (Y : Finset G) (L h : ℕ) :=
  ∃ (P : Profile G L) (d : G) (c : ℝ) (cost done : ℕ → ℝ),
    P.f = freq univ x ∧ P.Y = Y ∧ d ∈ Y ∧
    Process P x h (Fintype.card G) (start d) c cost done ∧
    Tendsto (fun t => (↑(Fintype.card G*h:ℕ):ℝ) + cost t) atTop
      (nhds ((↑(Fintype.card G*h:ℕ):ℝ)+c)) ∧
    Tendsto done atTop (nhds 1) ∧
    (↑(Fintype.card G*h:ℕ):ℝ)+c ≤ budget (Fintype.card G) L h ∧
    ∃ (a b : I ≃ G) (z : ℕ), Route P x h (Fintype.card G) (start d) a b z ∧
      (∀ i, x i = a i + b i) ∧ (z:ℝ) ≤ c ∧ Fintype.card G*h+z ≤ budget (Fintype.card G) L h

theorem frequent_abelian (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (small : Y.card ≤ L) (enough : Fintype.card G ≤ (∑ d ∈ Y, freq univ x d)*L)
    (big : Fintype.card G < 2^h) :
    Construction x Y L h := by
  have total : ∑ d, freq univ x d = Fintype.card G := by
    rw [show (∑ d, freq univ x d) = _ from sum_card_fiberwise_eq_card_filter univ univ x]
    simp [size]
  have hp : 0 < h := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,pow_zero] at big
    exact (Fintype.card_pos (α:=G)).not_ge (by omega)
  let P : Profile G L := ⟨freq univ x,Y,total,small,enough⟩
  obtain ⟨d,hd⟩ := P.member
  have limit := initial (P:=P) hd
  obtain ⟨c,cost,done,run⟩ := process_exists size zero (P:=P) (fun _ => rfl) big
    Fintype.card_pos le_rfl limit
  have bound := (add_le_add le_rfl (run.bound hp big le_rfl limit)).trans
    (initial_bound P d hp big)
  obtain ⟨a,b,z,route,cheap⟩ := run.route
  refine ⟨P,d,c,cost,done,rfl,rfl,hd,run,run.tends.1.const_add _,run.tends.2,bound,
    a,b,z,route,route.result,cheap,?_⟩
  exact_mod_cast (add_le_add le_rfl cheap).trans bound

omit [DecidableEq I] [Fintype I] [DecidableEq G] [Fintype G] [AddCommGroup G] in
theorem frequent_subset {n : ℕ} {f : G → ℕ} (two : 2 ≤ L)
    (mass : n ≤ 2*∑ d ∈ H, f d) (high : ∀ d ∈ H, n ≤ L^2*f d) :
    ∃ Y ⊆ H, Y.card ≤ L ∧ n ≤ (∑ d ∈ Y, f d)*L := by
  rcases le_total H.card L with few|many
  · exact ⟨H,Subset.refl _,few,mass.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ two)⟩
  obtain ⟨Y,sub,card⟩ := exists_subset_card_eq many
  refine ⟨Y,sub,card.le,?_⟩
  have bound := sum_le_sum (s:=Y) (fun d hd => high d (sub hd))
  rw [sum_const,card,smul_eq_mul,← mul_sum] at bound
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < L)
  exact bound.trans (le_of_eq (by ring))

theorem frequent_half (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (two : 2 ≤ L) (mass : Fintype.card G ≤ 2*∑ d ∈ H, freq univ x d)
    (high : ∀ d ∈ H, Fintype.card G ≤ L^2*freq univ x d)
    (big : Fintype.card G < 2^h) :
    ∃ Y ⊆ H, Construction x Y L h := by
  obtain ⟨Y,sub,small,enough⟩ := frequent_subset two mass high
  exact ⟨Y,sub,frequent_abelian size zero small enough big⟩

end ModularGame.Hierarchy
