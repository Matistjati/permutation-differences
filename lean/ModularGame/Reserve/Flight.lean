import ModularGame.Long.Performed
import ModularGame.Reserve.Deploy
import ModularGame.Reserve.Resolve
import ModularGame.Reserve.Terminal

/-!
# Adaptive walks followed by correction of their actual output

All trials are charged, including those on an unfavorable initial
sample. A timeout counts as a failure and does not run correction.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching Support

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I] {x y : I → G} {Q : Matching I G}
  {S : Finset G} {X : Finset I} {T w Λ L M F : ℕ} {k : Kit I}
  {h : Setup x S T w Λ L M F} {r : Report}

abbrev Kit.control (k : Kit I) (x y : I → G) (X : Finset I) (F L w Λ : ℕ) :=
  let a := k.depot univ X
  let z := Sum.elim x y
  controller a z F L w Λ (Long.Robust x X k.pop.card) (Performed a z F L w Λ)

abbrev Kit.beginAt (k : Kit I) (X : Finset I) (Q : Matching I G) :=
  initial (k.depot univ X) (lifted (k.mark X) Q)

def Flight (h : Setup x S T w Λ L M F) (k : Kit I) (X : Finset I) (y : I → G)
    (Q : Matching I G) (r : Report) :=
  let P := k.control x y X F L w Λ
  let s := k.beginAt X Q
  ∃ (p c : ℝ) (K : (Phase (I ⊕ I) G → ℝ) → ℝ) (f : Phase (I ⊕ I) G → Report),
    P.Terminal (attemptCharge (Sum.elim x y) w L) s (blockCount L Λ) p c K ∧
    (∀ t, P.Route s (blockCount L Λ) t → Resolves h y t.Q (f t)) ∧
    r = (Report.mix K f).add c

def flightCap (n L Λ : ℕ) :=
  (blockCount L Λ:ℝ)*(n*Λ) + finalCap n L Λ

theorem flight_exists (p : Packed x univ S (Fintype.card G) M F L w Λ k)
    (sample : X ⊆ k.pop) (len : X.card = poolSize F L w)
    (sub : Substitution x y (k.mark X) S (allowance F L w Λ))
    (ok : Open (k.depot univ X) (Sum.elim x y) F L w Λ (k.beginAt X Q) (blockCount L Λ)) :
    ∃ r, Flight h k X y Q r := by
  classical
  let _ : Nonempty Report := ⟨Report.fixed 0 0⟩
  have act := p.deploy h.size sample len sub
  have stock := p.stocked sample len y
  let P := k.control x y X F L w Λ
  let s := k.beginAt X Q
  obtain ⟨prob,run,_⟩ := schedule h.size stock act ok
  obtain ⟨c,paid,_⟩ := charged run
  obtain ⟨K,term⟩ := paid.terminal
  have all (t : Phase (I ⊕ I) G) (path : P.Route s (blockCount L Λ) t) :
      ∃ r, Resolves h y t.Q r := by
    obtain ⟨last,j,_,ready⟩ := path.result
    change Open (k.depot univ X) (Sum.elim x y) F L w Λ t j at ready
    exact h.resolve sub ready.ok ready.inside ready.floor last
  choose! f works using all
  exact ⟨_,prob,c,K,f,term,works,rfl⟩

def ValidReport (x : I → G) (r : Report) (b : ℝ) (good : Prop) :=
  r.Limits ∧ r.pay ≤ b ∧ 0 ≤ r.chance ∧ r.chance ≤ 1 ∧
  (good → 1/2 ≤ r.chance) ∧ (0 < r.chance → Witness x)

theorem Flight.check (a : Flight h k X y Q r)
    (ok : Open (k.depot univ X) (Sum.elim x y) F L w Λ (k.beginAt X Q) (blockCount L Λ)) :
    ValidReport x r (flightCap (Fintype.card G) L Λ) (Long.Robust x X k.pop.card) := by
  let _ := finite_matching (I ⊕ I) G
  obtain ⟨prob,c,K,f,term,post,rfl⟩ := a
  have law := term.law
  have run := term.charged.run
  have bounds := run.bounds
  have chance : (Report.mix K f).chance = prob :=
    Report.mix_chance law (fun t ht => (post t ht).result.2.1)
  have lim : (Report.mix K f).Limits := Report.mix_limits law (fun t ht => (post t ht).result.1)
  have charge : (Report.mix K f).pay ≤ prob * finalCap (Fintype.card G) L Λ :=
    Report.mix_cost law (fun t ht => (post t ht).result.2.2.1)
  have nn : 0 ≤ finalCap (Fintype.card G) L Λ := by unfold finalCap; positivity
  have bound := (charged_bound term.charged).2
  refine ⟨lim.add c,?_,?_⟩
  · exact add_le_add bound (charge.trans (mul_le_of_le_one_left nn bounds.2.1))
  change 0 ≤ (Report.mix K f).chance ∧ _
  simp only [Report.add,chance]
  refine ⟨bounds.1,bounds.2.1,fun good => ?_,fun pos => ?_⟩
  · exact run.success good (Nat.mul_pos h.size.lp (pow_pos h.size.pos _))
      (h.size.start_credit ok.ceiling)
  · obtain ⟨t,path⟩ := run.route pos
    exact (post t path).result.2.2.2

end ModularGame.Reserve
