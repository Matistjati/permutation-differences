import ModularGame.Outputs.Main

/-!
# Nonnegative charges in the late stages

The charges are real numbers, and some are the results of averaging
over intermediate states. Only values at reachable states are relevant.
The same is true for the charge of a continuation after recursion.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve
open Support Outputs

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x y : I → G} {Q : Matching I G}
  {S : Finset G} {X : Finset I} {T w Λ L M F : ℕ} {k : Kit I}
  {h : Setup x S T w Λ L M F} {r : Report}

section Correction
open Template

theorem correction_nonneg (P : Problem G) (l : Template.Law (Hierarchy.State G)) (t : ℕ) :
    0 ≤ (correctionReport P l).cost t := by
  have good : 0 ≤ fee P l := by
    have nn := l.nonneg
    have := l.prob_nonneg (finished P)
    unfold fee
    positivity
  change 0 ≤ l.restart (finished P) (fee P l) t
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact add_nonneg good (mul_nonneg (sub_nonneg.mpr (l.prob_le _)) ih)

theorem Resolves.price {U : Matching (I ⊕ I) G} (q : Resolves h y U r) (t : ℕ) :
    0 ≤ r.cost t := by
  obtain ⟨P,_,l,_,_,_,_,rfl⟩ := q
  exact correction_nonneg P l t

end Correction

theorem Family.Returned.price {K : AddSubgroup G} [Fintype K] {d : Family h K}
    {p a : (G ⧸ K) → Equiv.Perm K} (run : d.Returned p a r) (t : ℕ) :
    0 ≤ r.cost t := by
  obtain ⟨_,_,_,c,b,_,_,_,_,_,_,_,_,resolve,rfl⟩ := run
  exact add_nonneg (Nat.cast_nonneg c) (resolve.price t)

theorem Flight.price [Nonempty I] (run : Flight h k X y Q r) (t : ℕ) : 0 ≤ r.cost t := by
  let _ := Support.finite_matching (I ⊕ I) G
  obtain ⟨p,c,K,f,term,respond,rfl⟩ := run
  exact add_nonneg (charged_bound term.charged).1
    (cut_nonnegative term.law (fun s path => (respond s path).price t))

theorem init_nonneg (n L Λ : ℕ) : 0 ≤ initCap n L Λ := by
  unfold initCap
  positivity

end ModularGame.Reserve

namespace ModularGame.Outputs
open Support Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {S : Finset G}
  {T w Λ L M F : ℕ} {h : Setup x S T w Λ L M F}
  {K : AddSubgroup G} [Fintype K] [Fintype (G ⧸ K)]
  {d : Family h K} {kids : (G ⧸ K) → Report} {f : Family.Returns K → Report}
  {g : Family.Returns K → Answers I G} {P : (G ⧸ K) → Pair K K → Prop}
  {out : (G ⧸ K) → Answers K K} {paid : (G ⧸ K) → ℕ → ℝ}

theorem ReturnsLaw.price (later : ReturnsLaw d f g)
    (runs : ∀ i, Records (P i) (kids i) (out i) (paid i))
    (ok : ∀ i z, P i z → ∀ u, d.z i u = z.1 u + z.2 u)
    (t : ℕ) (nn : ∀ i, 0 ≤ paid i t) :
    0 ≤ familyPrice paid f (together out collect) t := by
  obtain ⟨⟨q,law,_⟩,_⟩ := together_law runs collect
  refine add_nonneg (sum_nonneg (fun i _ => nn i)) (cut_nonnegative (law t).1 ?_)
  intro z hz
  have allowed : d.allowed z := by
    obtain ⟨a,ha,rfl⟩ := hz
    exact fun i => ok i _ (ha i)
  exact (later z allowed).returned.price t

end ModularGame.Outputs
