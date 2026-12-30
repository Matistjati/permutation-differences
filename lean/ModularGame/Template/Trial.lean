import ModularGame.Template.Decisions
import ModularGame.Template.Sampling

/-!
# A correction trial succeeds with inverse-logarithmic probability

The finite count is over exactly one template, time, target, first
label and unused destination. Neither additional independent first
labels nor a random order for the greedy packing are needed.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

def loss (W A w : ℕ) := 3584*W*A*w

theorem batch_gain {n r p m Z H a e j w W A : ℕ}
    (np : 0 < n) (rp : 0 < r) (pp : 0 < p)
    (rich : n*r ≤ A*Z*m) (many : r*Z ≤ 4*w*H*a)
    (retained : a*p ≤ 2*e) (selection : e*m ≤ 64*n*ratio W r p*j) :
    r ≤ loss W A w*(j*H) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos np rp) pp)
  calc
    _ = r*p*(n*r) := by ring
    _ ≤ r*p*(A*Z*m) := Nat.mul_le_mul_left _ rich
    _ = p*A*m*(r*Z) := by ring
    _ ≤ p*A*m*(4*w*H*a) := Nat.mul_le_mul_left _ many
    _ = A*m*(4*w*H)*(a*p) := by ring
    _ ≤ A*m*(4*w*H)*(2*e) := Nat.mul_le_mul_left _ retained
    _ = 8*A*w*H*(e*m) := by ring
    _ ≤ 8*A*w*H*(64*n*ratio W r p*j) := Nat.mul_le_mul_left _ selection
    _ = _ := by unfold ratio loss; ring

theorem good_mass {r p m Z H a e w f s : ℕ}
    (many : r*Z ≤ 4*w*H*a) (retained : a*p ≤ 2*e)
    (axes : e*m ≤ 2*f) (counts : f*H ≤ s) :
    r*Z*p*m ≤ 16*w*s := by
  calc
    _ ≤ 4*w*H*a*p*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ many)
    _ = 4*w*H*m*(a*p) := by ring
    _ ≤ 4*w*H*m*(2*e) := Nat.mul_le_mul_left _ retained
    _ = 8*w*H*(e*m) := by ring
    _ ≤ 8*w*H*(2*f) := Nat.mul_le_mul_left _ axes
    _ = 16*w*(f*H) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ counts

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M : State G} {D r H W A w : ℕ} {x : I → ℕ → G}
  {B X : Finset G} {g : G → ℕ}

def candidates (M : State G) (_g : G → ℕ) (B : Finset G)
    (x : I → ℕ → G) (D r : ℕ) :=
  univ.filter (fun a => 0 < visits M.σ x D B a ∧ ¬ interrupt M B x D r a)

def group (M : State G) (g : G → ℕ) (B : Finset G)
    (x : I → ℕ → G) (D r i : ℕ) :=
  bucket (candidates M g B x D r) (visits M.σ x D B) i

def pole (σ : Equiv.Perm G) (z : Sample I G) := start σ z.1 + z.2

structure Inputs (M : State G) (g : G → ℕ) (B X : Finset G)
    (x : I → ℕ → G) (D r W A w : ℕ) : Prop where
  supply : Stock M g X D x
  active : B ⊆ M.active g r
  prepared : Prepared (unused M) X W
  small : 2*(D+1) ≤ X.card
  enough : Fintype.card G*r ≤ A*(D*B.card)*(unused M).card
  cap : D*B.card*(unused M).card ≤ W*r*Fintype.card G
  number : Fintype.card I = r
  rp : 0 < r
  log : D < 2^w
  wp : 0 < w
  ap : 0 < A

def BatchHit (M : State G) (g : G → ℕ) (B X : Finset G)
    (x : I → ℕ → G) (D r W A w : ℕ) (z : Sample I G) :=
  ∃ i < w, z.1 ∈ all M x D (group M g B x D r i) X ∧
    ∀ S, Probed M x D (group M g B x D r i) X W (pole M.σ z) S →
      r ≤ loss W A w*(S.card * 2^i)

def Hit (M : State G) (g : G → ℕ) (B X : Finset G)
    (x : I → ℕ → G) (D r W A w : ℕ) (z : Sample I G) :=
  interrupt M B x D r z.1.1 ∨ BatchHit M g B X x D r W A w z

def winning (M : State G) (g : G → ℕ) (B X : Finset G)
    (x : I → ℕ → G) (D r W A w : ℕ) :=
  (coins univ X (unused M)).filter (Hit M g B X x D r W A w)

namespace Inputs

variable (q : Inputs M g B X x D r W A w)
omit [DecidableEq I] in
theorem suitable (i : ℕ) : Suitable M B x D r (2^i) (group M g B x D r i) := by
  intro a ha
  obtain ⟨hit,bad⟩ := (mem_filter.mp (mem_filter.mp ha).1).2
  exact ⟨continue_path hit bad,
    (dyadic (A:=candidates M g B x D r) (c:=visits M.σ x D B)
      (fun a ha => (mem_filter.mp ha).2.1) ha).1⟩

include q

theorem early (many : Fintype.card I*(D*B.card) ≤
    2*∑ a ∈ univ \ candidates M g B x D r, visits M.σ x D B a) :
    Fintype.card I*(D*B.card)*X.card*(unused M).card ≤ 16*w*
      sumWeight (visits M.σ x D B) (winning M g B X x D r W A w) := by
  let c := visits M.σ x D B
  let E := coins (univ \ candidates M g B x D r) X (unused M)
  let F := winning M g B X x D r W A w
  have work : sumWeight c E ≤ sumWeight c F := by
    have eq : sumWeight c E = ∑ z ∈ E.filter (fun z => 0 < mult c z), mult c z := by
      rw [sumWeight,sum_filter]
      apply sum_congr rfl
      intro z _
      split <;> omega
    rw [eq]
    apply sum_le_sum_of_subset
    intro z hz
    obtain ⟨mem,vis⟩ := mem_filter.mp hz
    have out := (mem_sdiff.mp (mem_product.mp (mem_product.mp mem).1).1).2
    exact mem_filter.mpr ⟨coin_sub (Subset.refl E) mem,
      Or.inl (Classical.byContradiction fun none => out (mem_filter.mpr
        ⟨mem_univ _,vis,none⟩))⟩
  unfold E c at work
  rw [coin_mass] at work
  have le := Nat.mul_le_mul_right (unused M).card (Nat.mul_le_mul_right X.card many)
  have two : 2 ≤ 16*w := by have := q.wp; omega
  apply le_trans _ (Nat.mul_le_mul_right _ two)
  unfold F at work
  linarith only [le,work]

theorem large_class {i : ℕ} (hi : i < w)
    (many : Fintype.card I*(D*B.card) ≤
      4*w*2^i*(group M g B x D r i).card) :
    Fintype.card I*(D*B.card)*X.card*(unused M).card ≤ 16*w*
      sumWeight (visits M.σ x D B) (winning M g B X x D r W A w) := by
  let c := visits M.σ x D B
  let T := group M g B x D r i
  let V := points M.σ x D
  let E := all M x D T X
  let R := unused M
  let J := ratio W (Fintype.card I) X.card
  let poleSet := axes (pressure M.σ V) E (start M.σ) R J
  let P := (E ×ˢ R).filter (fun z => pole M.σ z ∈ poleSet)
  have size (a : Core I G) (_ : a ∈ T) : (V a).card ≤ D+1 := point_count _ _ _ _
  have sub : E ⊆ T ×ˢ X := filter_subset _ _
  have kept : T.card*X.card ≤ 2*E.card := record_count M.σ size q.small
  have cap (j : I) : (byIndex T j).card*R.card ≤ W*Fintype.card I*Fintype.card G := by
    have le : (byIndex T j).card ≤ D*B.card :=
      (Nat.le_mul_of_pos_right _ (show 0 < 2^i by positivity)).trans
        (class_cap (A:=T) (fun a ha => (suitable (M:=M) (B:=B) (x:=x) (D:=D) (r:=r) (g:=g) i a ha).2) j)
    rw [q.number]
    exact (Nat.mul_le_mul_right _ le).trans q.cap
  have bill := conflict_bill q.prepared sub
    (by have := q.small; omega : D+1 ≤ X.card) size (through_points _ _ _ _) cap M.σ
  have pp := card_pos.mpr q.prepared.pos
  have ip := q.number.symm ▸ q.rp
  have jp : 0 < J := by unfold J ratio; have := q.prepared.wp; positivity
  have draws : E.card*R.card ≤ 2*P.card := axis_draws M.σ jp bill
  have ins : P ⊆ coins T X R := (filter_subset _ _).trans
    (product_subset_product sub (Subset.refl _))
  have win : P ⊆ winning M g B X x D r W A w := by
    intro z hz
    obtain ⟨hit,good⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨coin_sub ins hz,Or.inr ⟨i,hi,(mem_product.mp hit).1,?_⟩⟩
    intro S scan
    have select := chosen_size good scan jp
    rw [q.number] at many
    unfold J at select
    rw [q.number] at select
    exact batch_gain Fintype.card_pos q.rp pp q.enough many kept select
  exact good_mass many kept draws ((pickup (c:=c)
    (fun a ha => (suitable (M:=M) (B:=B) (x:=x) (D:=D) (r:=r) (g:=g) i a ha).2) ins).trans (sum_le_sum_of_subset win))

theorem success :
    Fintype.card I*(D*B.card)*X.card*(unused M).card ≤ 16*w*
      sumWeight (visits M.σ x D B) (winning M g B X x D r W A w) := by
  let c := visits M.σ x D B
  let T := candidates M g B x D r
  by_cases many : Fintype.card I*(D*B.card) ≤ 2*∑ a ∈ univ \ T, c a
  · exact q.early many
  have bulk : Fintype.card I*(D*B.card) ≤ 2*∑ a ∈ T, c a := by
    have eq := sum_sdiff (f:=c) (subset_univ T)
    rw [show (∑ a, c a) = _ from total_visits M.σ x D B] at eq
    omega
  obtain ⟨i,hi,top⟩ := popular (A:=T) (c:=c) q.wp
    (fun _ _ => (visits_le _ _ _ _ _).trans_lt q.log)
  have band := sum_le_card_nsmul (bucket T c i) c (2*2^i) (fun _ ha =>
    (dyadic (A:=T) (c:=c) (fun _ h => (mem_filter.mp h).2.1) ha).2.le)
  rw [smul_eq_mul] at band
  apply q.large_class hi
  change _ ≤ 4*w*2^i*(bucket T c i).card
  linarith only [bulk,top,Nat.mul_le_mul_left w band]

end Inputs
end ModularGame.Template

