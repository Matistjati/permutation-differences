import ModularGame.Template.Proposal

/-!
# Installing a low-conflict scan

The budget is counted by displacement value, including the first
labels. Spending any selected subsequences of distinct templates
is allowed, even if a displacement occurs many times.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {M : State G} {D r H W : ℕ} {x : I → ℕ → G}
  {B X : Finset G} {A : Finset (Core I G)} {S : Finset (Rec I G)}
  {g : G → ℕ} {h : G}

def Stock (M : State G) (g : G → ℕ) (X : Finset G) (D : ℕ) (x : I → ℕ → G) :=
  ∀ d, (∑ i, freq (range D) (x i) d) + freq X id d ≤ g d - M.count d

omit [DecidableEq I] [Fintype G] in
theorem Stock.available (q : Stock M g X D x) (i : I) : Deficit M g (x i) D := by
  intro d
  exact (single_le_sum (f:=fun i => freq (range D) (x i) d)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ((Nat.le_add_right _ _).trans (q d))

omit [Fintype G] in
theorem Stock.spent (q : Stock M g X D x)
    (pool : ∀ a ∈ S, a.2 ∈ X)
    (ids : Set.InjOn (fun a : Rec I G => a.1.1) ↑S)
    (first : Set.InjOn Prod.snd (↑S : Set (Rec I G))) (d : G) :
    ∑ a ∈ S, need x D a d ≤ g d - M.count d := by
  apply le_trans _ (q d)
  simp only [need,sum_add_distrib]
  apply Nat.add_le_add
  · apply le_trans _ (sum_le_sum_of_subset (subset_univ (S.image (fun a => a.1.1))))
    rw [sum_image ids]
  apply le_trans _ (card_le_card (filter_subset_filter (fun v => id v = d)
    (show S.image Prod.snd ⊆ X from image_subset_iff.mpr pool)))
  rw [card_filter,sum_image first]
  exact le_rfl

def Suitable (M : State G) (B : Finset G) (x : I → ℕ → G)
    (D r H : ℕ) (A : Finset (Core I G)) :=
  ∀ a ∈ A, Remains M B x D r a ∧ H ≤ visits M.σ x D B a

abbrev all (M : State G) (x : I → ℕ → G) (D : ℕ) (A : Finset (Core I G))
    (X : Finset G) := records A X M.σ (points M.σ x D)

def Probed (M : State G) (x : I → ℕ → G) (D : ℕ) (A : Finset (Core I G))
    (X : Finset G) (W : ℕ) (h : G) (S : Finset (Rec I G)) :=
  Scan (conflict M.σ (points M.σ x D)) (pressure M.σ (points M.σ x D))
    (onAxis (all M x D A X) (start M.σ) (unused M) h)
    (ratio W (Fintype.card I) X.card) S

theorem Probed.execute (scan : Probed M x D A X W h S) (supply : Stock M g X D x)
    (active : B ⊆ M.active g r) (suitable : Suitable M B x D r H A) :
    ∃ N c, Batch M N g r (S.card*H) h c := by
  have info (a : Rec I G) (ha : a ∈ S) :
      a.1 ∈ A ∧ a.2 ∈ X ∧ start M.σ a ∉ points M.σ x D a.1 ∧ h-start M.σ a ∈ unused M := by
    obtain ⟨hit,ready⟩ := mem_filter.mp (Scan.sub scan ha)
    obtain ⟨old,first,fresh⟩ := mem_records.mp hit
    exact ⟨old,first,fresh,ready⟩
  have each (a : Rec I G) (ha : a ∈ S) :
      Proposal M B h (vertices M.σ (points M.σ x D) a) (need x D a) H := by
    obtain ⟨old,_,fresh,ready⟩ := info _ ha
    obtain ⟨c,many⟩ := suitable _ old
    exact single (active.trans (filter_subset _ _)) c many fresh ready
  have distinct := fun a ha b hb ne => apart (Scan.clean scan a ha b hb ne)
  have joined := Proposal.combine each fun a ha b hb ne => (distinct a ha b hb ne).2.2
  have ids : Set.InjOn (fun a : Rec I G => a.1.1) ↑S :=
    fun a ha b hb eq => Classical.byContradiction fun ne => (distinct a ha b hb ne).1 eq
  have first : Set.InjOn Prod.snd (↑S : Set (Rec I G)) :=
    fun a ha b hb eq => Classical.byContradiction fun ne => (distinct a ha b hb ne).2.1 eq
  exact joined.execute (supply.spent (fun a ha => (info a ha).2.1) ids first) active

end ModularGame.Template

