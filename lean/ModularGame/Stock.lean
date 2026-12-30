import ModularGame.Debit

/-!
# Keeping enough labels available

A seed reserve supplies a baseline multiplicity for a large set of
labels. A separate reserve consists of disjoint lists whose labels
generate a sufficiently large subgroup. If some labels cease to be
available, all their entries in the lists can be charged to spent
occurrences. Thus at least one whole list remains available.
-/
open Finset
noncomputable section
namespace ModularGame.Few

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {D F : Finset G} {x : I → G} {S A B : Finset I}
  {L u w m T : ℕ}

def amount (x : I → G) (A : Finset I) (d : G) := (A.filter (fun i => x i = d)).card

def available (x : I → G) (F : Finset G) (S : Finset I) (u w : ℕ) :=
  F.filter (fun d => threshold u w F.card ≤ amount x S d)

def Robust (x : I → G) (B : Finset I) (u T : ℕ) :=
  ∀ C ⊆ B, C.card ≤ T → u ≤ (Flow.reach ((B \ C).image x)).card

theorem robust_of_lists {E : Fin (T+1) → Finset I}
    (inside : ∀ i, E i ⊆ B)
    (apart : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (span : ∀ i, u ≤ (Flow.reach ((E i).image x)).card) :
    Robust x B u T := by
  intro C _ size
  have some : ∃ i, E i ⊆ B \ C := by
    by_contra! h
    have meet (i : Fin (T+1)) : ∃ v ∈ E i, v ∈ C := by
      obtain ⟨v,hv,bad⟩ := not_subset.mp (h i)
      exact ⟨v,hv,by_contra fun miss => bad (mem_sdiff.mpr ⟨inside _ hv,miss⟩)⟩
    choose z member hit using meet
    have inj : Function.Injective z := by
      intro i j eq
      by_contra ne
      exact disjoint_left.mp (apart i j ne) (member i) (eq.symm ▸ member j)
    have sub : univ.image z ⊆ C := image_subset_iff.mpr (fun i _ => hit i)
    have le := (card_le_card sub).trans size
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨i,hi⟩ := some
  exact (span i).trans (card_le_card (Flow.reach_mono (image_mono x hi)))

structure Stock (x : I → G) (A B : Finset I) (F : Finset G) (L u w : ℕ) : Prop where
  large : 2*L ≤ F.card
  small : F.card ≤ u
  seed : B ⊆ A
  base : ∀ d ∈ F, 2 * threshold u w F.card ≤ amount x B d
  labels : ∀ i ∈ A \ B, x i ∈ F
  robust : Robust x (A \ B) u (budget u w)

omit [AddCommGroup G] [Fintype G] in
theorem split_amount (x : I → G) (d : G) (sub : B ⊆ A) :
    amount x (A \ B) d + amount x B d = amount x A d := by
  unfold amount
  have eq : (A \ B).filter (fun i => x i = d) =
      A.filter (fun i => x i = d) \ B.filter (fun i => x i = d) := by
    ext i
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ sub)

namespace Stock

theorem remove (stock : Stock x A B F L u w)
    (sub : S ⊆ A) (spent : A.card ≤ S.card + budget u w) :
    let E := F \ available x F S u w
    E.card * threshold u w F.card + ((A \ B).filter (fun i => x i ∈ E)).card ≤ budget u w := by
  intro E
  let k := threshold u w F.card
  have step (d : G) (hd : d ∈ E) : k + amount x (A \ B) d ≤ amount x (A \ S) d := by
    obtain ⟨mem,bad⟩ := mem_sdiff.mp hd
    have small : amount x S d < k := lt_of_not_ge (fun e => bad (mem_filter.mpr ⟨mem,e⟩))
    have base : 2*k ≤ amount x B d := stock.base d mem
    have a := split_amount x d stock.seed
    have b := split_amount x d sub
    omega
  have total := sum_le_sum step
  unfold amount at total
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter,
    sum_card_fiberwise_eq_card_filter] at total
  exact total.trans ((card_filter_le _ _).trans (by have := card_sdiff_add_card_eq_card sub; omega))

theorem half (stock : Stock x A B F L u w) (lp : 0 < L)
    (sub : S ⊆ A) (spent : A.card ≤ S.card + budget u w) (wp : 0 < w) :
    F.card ≤ 2*(available x F S u w).card := by
  let E := F \ available x F S u w
  have fp : 0 < F.card := by have := stock.large; omega
  have a : E.card * threshold u w F.card ≤ budget u w :=
    (Nat.le_add_right _ _).trans (stock.remove sub spent)
  have size := card_sdiff_add_card_eq_card (show available x F S u w ⊆ F from filter_subset _ _)
  have le : 4*E.card ≤ F.card := by
    have up := fp.trans_le stock.small
    have tp : 0 < budget u w := by unfold budget; positivity
    apply Nat.le_of_mul_le_mul_right _ tp
    have b := Nat.mul_le_mul_right F.card a
    have c := Nat.mul_le_mul_left E.card (ceil_lower fp (4*budget u w))
    unfold threshold at b
    linarith
  unfold E at le
  omega

theorem span (stock : Stock x A B F L u w)
    (sub : S ⊆ A) (spent : A.card ≤ S.card + budget u w) :
    u ≤ (Flow.reach (available x F S u w)).card := by
  let D := available x F S u w
  let C := (A \ B).filter (fun i => x i ∈ F \ D)
  have size : C.card ≤ budget u w := (Nat.le_add_left _ _).trans (stock.remove sub spent)
  have reach := stock.robust C (filter_subset _ _) size
  apply reach.trans
  apply card_le_card
  apply Flow.reach_mono
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  obtain ⟨mem,good⟩ := mem_sdiff.mp hi
  by_contra bad
  exact good (mem_filter.mpr ⟨mem,mem_sdiff.mpr ⟨stock.labels _ mem,bad⟩⟩)

theorem ready (stock : Stock x A B F L u w) (sub : S ⊆ A)
    (spent : A.card ≤ S.card + budget u w) (wp : 0 < w)
    (stage : Stage (Fintype.card G) L u m) :
    let D := available x F S u w
    L ≤ D.card ∧ u ≤ (Flow.reach D).card ∧ Reserve x D S L u m w := by
  intro D
  have le : F.card ≤ 2*D.card := stock.half stage.lp sub spent wp
  have a := stock.large
  have lp := stage.lp
  have large : L ≤ D.card := by omega
  refine ⟨large,stock.span sub spent,?_⟩
  intro d hd
  exact (stage.needed_le wp large (by omega : 0 < F.card) stock.small le).trans
    (mem_filter.mp hd).2

end Stock
end ModularGame.Few
