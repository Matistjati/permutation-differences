import ModularGame.Selection
import ModularGame.Limit

/-!
# Packing short paths for every extension permutation

Given the flow, the statement records the exact finite experiment
of assigning independent final labels to the indexed paths. At least
half the draws admit a large compatible selection. The separate
greedy-prefix and axis lemmas bound the probability of finding such
a selection. The final theorem also accounts for the randomness in
preparing the holes.
-/
open Finset
noncomputable section
namespace ModularGame.Append
open Flow.Split Endpoints

variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {D T H : Finset G} {σ : Equiv.Perm G}
  {R B C K A r : ℕ} {P : Multiset (Journey T σ)}

def Choice (H D : Finset G) (R B r : ℕ) (P : Multiset (Journey T σ))
    (t : Idx P → G) (x : Draw (Idx P) D) :=
  ∃ (h : G) (W : Finset (Idx P)),
    Selected H (endpoint (base P) x) t (conflicts P) h W ∧
    H.card * target H D R ≤ 8448 * Fintype.card G * (1+B) * (1+4*r) * W.card

open scoped Classical in
def successful (H D : Finset G) (R B r : ℕ) (P : Multiset (Journey T σ))
    (t : Idx P → G) :=
  univ.filter (Choice H D R B r P t)

def Productive (H D T : Finset G) (R B C r : ℕ) (σ : Equiv.Perm G) :=
  ∃ (P : Multiset (Journey T σ)) (t : Idx P → G), Short H D T R B C σ P ∧
    (∀ i, t i ∈ H) ∧ (∀ i, (pathAt P i).start-t i ∈ D) ∧
    Fintype.card (Draw (Idx P) D) ≤ 2*(successful H D R B r P t).card

theorem productive (short : Short H D T R B C σ P)
    (two : 2 ≤ H.card) (dp : 0 < D.card) (copies : 0 < R)
    (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ A)
    (test : limit H D K) (rp : 0 < r)
    (rate : Enough (Fintype.card G) H.card D.card R B C K A r) :
    Productive H D T R B C r σ := by
  classical
  have cap (q : G) : load (fun i => (pathAt P i).start) q ≤ supplyAt H D R q := by
    rw [load,starts_card]
    exact short.first _
  obtain ⟨t,mem,allowed,tcap⟩ := allocate cap
  have endcap (q : G) : load (base P) q ≤ B := by rw [load,base_card]; exact short.last _
  have half := success dp endcap test (conflicts_ne P)
  have many : 3 * target H D R ≤ 4 * Fintype.card (Idx P) := by
    rw [index_count]
    exact short.many
  have hp : 0 < H.card := by omega
  have fp : 0 < target H D R := Nat.mul_pos hp (Nat.mul_pos copies dp)
  refine ⟨P,t,short,mem,allowed,half.trans (Nat.mul_le_mul_left 2 (card_le_card ?_))⟩
  intro x good
  exact mem_filter.mpr ⟨mem_univ _,selection two dp fp many mem tcap
    (conflicts_symm P) short.conflicts_le flat rp rate good⟩

theorem Choice.disjoint {t : Idx P → G} {x : Draw (Idx P) D}
    {h : G} {W : Finset (Idx P)}
    (family : Selected H (endpoint (base P) x) t (conflicts P) h W)
    (i : Idx P) (hi : i ∈ W) (j : Idx P) (hj : j ∈ W) (ne : i ≠ j) (v : G) :
    (pathAt P i).visits v = 0 ∨ (pathAt P j).visits v = 0 := by
  by_contra! shared
  have a : i ∈ through P v := mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero shared.1⟩
  have b : j ∈ through P v := mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero shared.2⟩
  exact family.clean hi hj ne (mem_biUnion.mpr ⟨v,mem_univ _,mem_offDiag.mpr ⟨a,b,ne⟩⟩)

open Mixing

variable {I : Type*} {M : Matching I G} {x : I → G} {a L η θ : ℝ} {j : ℕ}

theorem compare {f g : Matching I G → ℝ} (ok : M.Valid x)
    (dom : ∀ N, N.holes.card = M.holes.card → f N ≤ g N) (p : ℕ) :
    forecast x f p M ≤ forecast x g p M := by
  induction p generalizing M with
  | zero => exact dom M rfl
  | succ p ih =>
    rw [forecast,forecast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro e he
    exact ih (swap_valid ok he) (fun N size => dom N (size.trans (swap_size ok he)))

open scoped Classical in
def lacks (H D T : Finset G) (R B C r : ℕ) : ℝ :=
  if ∃ σ, ¬ Productive H D T R B C r σ then 1 else 0

open scoped Classical in
def atypical (H : Finset G) (θ : ℝ) : ℝ :=
  if ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ θ ≤ ‖spectrum H χ‖ then 1 else 0

theorem bad_components (two : 2 ≤ H.card) (dp : 0 < D.card) (copies : 0 < R)
    (rp : 0 < r) (spectrumCap : θ^2 ≤ A)
    (rate : Enough (Fintype.card G) H.card D.card R B C K A r)
    (T : Finset G) :
    lacks H D T R B C r ≤
      noShort H D T R B C + noLimit H D K + atypical H θ := by
  unfold lacks noShort noLimit atypical
  split_ifs <;> norm_num
  all_goals
    rename_i failure short test spectral
    obtain ⟨σ,bad⟩ := failure
    push Not at short spectral
    obtain ⟨P,paths⟩ := short σ
    have flat (χ : AddChar G ℂ) (ne : χ ≠ 0) : ‖spectrum H χ‖^2 ≤ A := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (spectral χ ne).le 2).trans spectrumCap
    exact (bad (productive paths two dp copies flat test rp rate)).elim

def totalError (n m d j Q K steps : ℕ) (L a η : ℝ) :=
  ((j:ℝ)+1) * n * Flow.errorRate n m steps Q L +
    n * errorRate n m d steps K η + 4*(n:ℝ)*Real.exp (-(a^2)/(18*m))

/-- High probability over the actual flip process of reaching a state
where every extension permutation admits short paths with the stated
independent-label success probability. -/
theorem packed_tail {g : G} {Q : ℕ} (hg : g ∈ D) (big : Fintype.card G < 2^j)
    (lo : D.card ≤ Q) (hi : Q ≤ (Flow.reach D).card) (copies : 0 < R)
    (ratio : (R:ℝ)*D.card ≤ 2*(Q:ℝ)) (lp : (3*(4*j+1):ℕ) ≤ L)
    (exit : 2*L ≤ B) (throughCap : B + 4*(R:ℝ)*(2*L)^3 ≤ C)
    (rp : 0 < r) (ap : 0 ≤ a) (hp : 0 < η) :
    ∃ T ⊆ D, g ∈ T ∧ T.card ≤ 4*j+1 ∧
      ∀ (x : I → G) (M : Matching I G) (steps : ℕ), M.Valid x → 2 ≤ M.holes.card →
        (2 * (bias M.holes.card steps + a))^2 ≤ A →
        Enough (Fintype.card G) M.holes.card D.card R B C K A r →
        forecast x (fun N => lacks N.holes D T R B C r) steps M ≤
          totalError (Fintype.card G) M.holes.card D.card j Q K steps L a η := by
  classical
  obtain ⟨T,sub,mem,sz,short⟩ := short_tail (I:=I) hg big lo hi ratio lp exit throughCap
  refine ⟨T,sub,mem,sz,?_⟩
  intro x M steps ok two spectral rate
  have pos : 0 < M.holes.card := by omega
  have dp := card_pos.mpr ⟨g,hg⟩
  let θ := 2 * (bias M.holes.card steps + a)
  have union (N : Matching I G) (size : N.holes.card = M.holes.card) :
      lacks N.holes D T R B C r ≤
        noShort N.holes D T R B C + noLimit N.holes D K + atypical N.holes θ :=
    bad_components (by rwa [size]) dp copies rp spectral (by rwa [size]) T
  apply (compare ok union steps).trans
  unfold totalError
  rw [forecast_add,forecast_add]
  exact add_le_add (add_le_add (short x M ok pos steps) (limit_tail ok pos D steps K hp))
    (spectral_tail ok pos steps ap)

end ModularGame.Append
