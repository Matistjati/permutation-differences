import ModularGame.Reserve.Substitution
import ModularGame.Partial.Main

/-!
# Starting with or without temporary labels

Every successful early trace yields the stated number of pending
labels, without a zero-sum assumption. We keep the expected charge
and the success and cost limits of the full trial process.
-/

open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Matching

variable {n S F L R w : ℕ} {c : ℝ}

def earlyPrice (n L w : ℕ) := 2^79 * n * L * w^5

theorem early_budget (np : 0 < n) (many : n ≤ 8*S)
    (charge : c*S ≤ Partial.budget n w (8*L)) :
    c ≤ earlyPrice n L w := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < S by exact_mod_cast (by omega : 0 < S))
  apply charge.trans
  exact_mod_cast (show Partial.budget n w (8*L) ≤ earlyPrice n L w*S by
    unfold Partial.budget earlyPrice
    linarith only [Nat.mul_le_mul_left (2^76*n*L*w^5) many])

theorem early_setting (big : n < 2^w) (lo : 16 ≤ w) (np : 0 < n)
    (pop : S ≤ n) (many : n ≤ 8*S) (fp : 0 < F) (cap : F ≤ R*L) :
    Partial.Setting n S w (min F S) (8*L) R := by
  have pos := fp.trans_le cap
  have rp := Nat.pos_of_mul_pos_right pos
  have lp := Nat.pos_of_mul_pos_left pos
  refine ⟨big,lo,pop,lt_min fp (by omega),min_le_right _ _,by omega,rp,?_⟩
  apply (Nat.mul_le_mul many ((min_le_left F S).trans cap)).trans
  exact le_of_eq (by ring)

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Q : Matching I G}

def EarlyRoute (y : I → G) (F L R w : ℕ) (Q : Matching I G) :=
  let Z := light univ y F
  Partial.Route y Z w (min F Z.card) (8*L) R (Matching.empty I G) Q

def Early (y : I → G) (F L R w : ℕ) : Prop :=
  let Z := light univ y F
  ∃ (c : ℝ) (cost done : ℕ → ℝ),
    Partial.Process y Z w (min F Z.card) (8*L) R (Matching.empty I G) c cost done ∧
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) ∧
    c ≤ earlyPrice (Fintype.card G) L w ∧ (∃ Q, EarlyRoute y F L R w Q) ∧
    ∀ Q, EarlyRoute y F L R w Q → Q.Valid y ∧ Q.pending.card = R ∧ Q.holes.card = R

omit [DecidableEq I] [AddCommGroup G] [Fintype G] in
theorem light_cap (y : I → G) (F : ℕ) (g : G) :
    freq (light univ y F) y g ≤ min F (light univ y F).card := by
  refine le_min ?_ (card_le_card (filter_subset _ _))
  unfold light
  rw [freq_filtered univ y (fun d => freq univ y d ≤ F)]
  split
  · assumption
  · exact Nat.zero_le _

theorem early (size : Fintype.card I = Fintype.card G)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w)
    (many : Fintype.card G ≤ 8*(light univ y F).card)
    (fp : 0 < F) (cap : F ≤ R*L) (small : R ≤ Fintype.card G) :
    Early y F L R w := by
  have pop : (light univ y F).card ≤ Fintype.card G := (card_le_univ _).trans size.le
  have s := early_setting big lo Fintype.card_pos pop many fp cap
  obtain ⟨c,cost,done,run,price,success,charge,Q,route,_⟩ :=
    Partial.partial_abelian size (light_cap y F) s small
  refine ⟨c,cost,done,run,price,success,early_budget Fintype.card_pos many charge,
    ⟨Q,route⟩,?_⟩
  intro N path
  obtain ⟨ok,endpt⟩ := Partial.Route.result path size (light_cap y F) (empty_valid y)
  exact ⟨ok,endpt,(ok.pending_holes size).symm.trans endpt⟩

variable {A : Finset I} {T : Finset G} {M b : ℕ}

theorem early_replaced (size : Fintype.card I = Fintype.card G)
    (big : Fintype.card G < 2^w) (lo : 16 ≤ w)
    (many : Fintype.card G ≤ 4*(light univ x F).card)
    (fp : 0 < F) (cap : F ≤ R*L) (small : R ≤ Fintype.card G)
    (thin : 8*(A.card+T.card*M) ≤ Fintype.card G)
    (top : ∀ g ∈ T, freq univ x g ≤ M) (room : A.card ≤ T.card*b) :
    ∃ y, Substitution x y A T b ∧ Early y F L R w ∧
      ∀ Q, EarlyRoute y F L R w Q →
      (lifted A Q).Valid (Sum.elim x y) ∧ (lifted A Q).holes.card = R ∧
      (lifted A Q).used ⊆ univ.disjSum A ∧ Disjoint (lifted A Q).used (A.image Sum.inl) := by
  obtain ⟨y,s⟩ := distribute x room
  have loss := s.mass top F
  have many' : Fintype.card G ≤ 8*(light univ y F).card := by omega
  have start := early size big lo many' fp cap small
  refine ⟨y,s,start,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := start
  intro Q path
  obtain ⟨ok,_,holes⟩ := all Q path
  have valid := s.lift_valid ok
  obtain ⟨inc,dis,eq⟩ := lift_parts Q A (subset_univ _)
  exact ⟨valid,by rwa [valid.card_holes,eq,← ok.card_holes],inc,dis⟩

end ModularGame.Reserve
