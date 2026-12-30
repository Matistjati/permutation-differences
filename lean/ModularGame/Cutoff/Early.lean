import ModularGame.Cutoff.Core
import ModularGame.Operational.Partial.MarkedPrice

/-!
# Capping the requests of a delivery

The capped partial matching can replace the original one in an
arbitrary continuation, since both cutoff laws converge to the same
expectation for every test.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

theorem same_of_laws {A : Type*} {P : A → Prop} {s d c e : ℕ → ℝ} {E F : Kernel A}
    (l : Outputs.Law P s E) (r : Outputs.Law P d F)
    (fees : Common c e) (tests : ∀ u, Common (fun t => E t u) (fun t => F t u))
    (nn : ∀ t, 0 ≤ e t) :
    Same P ⟨E,c⟩ ⟨F,e⟩ := by
  refine ⟨?_,?_,fees,tests,nn⟩
  · rw [done_eq l c]
    exact l
  rw [done_eq r e]
  exact r

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {w L F R : ℕ} {c : ℝ} {cost done : ℕ → ℝ}
  {eval : (Matching I G → ℝ) → ℝ} {cut : (Matching I G → ℝ) → ℕ → ℝ}

def Sums (x : I → G) (z : Pair I G) := ∀ i, x i = z.1 i + z.2 i

def Acquired (x : I → G) (Z : Finset I) (w F L R : ℕ) (M : Matching I G)
    (a : Run (Matching I G)) :=
  ∃ c pay ready ev k, Operational.Early.CappedDelivery x Z w F L R M c pay ready ev k ∧
    a = ⟨fun t u => k u t,pay⟩

theorem acquire (h : Delivery x Z w F L R M c cost done eval cut)
    (size : Fintype.card I = Fintype.card G) (cap : ∀ v, freq Z x v ≤ F) :
    ∃ b, Acquired x Z w F L R M b ∧
      Same (Partial.Route x Z w F L R M) ⟨fun t u => cut u t,cost⟩ b := by
  obtain ⟨pay,ready,k,act⟩ := Operational.Early.synchronize h
  have l : Outputs.Law (Partial.Route x Z w F L R M) done (fun t u => cut u t) :=
    h.cut_law size cap
  have r : Outputs.Law (Partial.Route x Z w F L R M) ready (fun t u => k u t) :=
    act.law size cap
  refine ⟨_,⟨c,pay,ready,eval,k,act,rfl⟩,same_of_laws l r
    ⟨_,(h.process.tends size cap).1,(act.tends size cap).1⟩ ?_ (act.price size cap)⟩
  intro u
  exact ⟨_,h.tends size cap u,
    act.varies size cap (u:=fun _ => u) (v:=u) (fun _ => tendsto_const_nhds)⟩

end ModularGame.Cutoff
