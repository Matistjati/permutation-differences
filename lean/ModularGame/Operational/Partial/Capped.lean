import ModularGame.Operational.Partial.Joint
import ModularGame.Outputs.Repeat
import ModularGame.Outputs.Partial

/-!
# A common cutoff on all exchanges in an early trial

The underlying pool law takes an incoming index after seeing the
entire earlier history. Each exchange now has a cap on failed draws.
If the cap interrupts the acquisition, no continuation is applied.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Support
open Matching Mixing

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M : Matching I G} {x : I → G} {Z X : Finset I}
  {m d : ℕ} {eval : Law I G} {c : ℝ} {cost : ℕ → ℝ} {sample : Tests I G}

theorem Truncated.varies (run : Truncated x Z m M X d eval c sample cost)
    {u : ℕ → Test I G} {v : Test I G}
    (lim : ∀ N T, Held x Z m N T → T.card = X.card+d →
      Tendsto (fun t => u t N T) atTop (nhds (v N T))) :
    Tendsto (fun t => sample (u t) t) atTop (nhds (eval v)) := by
  induction run with
  | done a => exact lim _ _ a rfl
  | @next M X j f i P d child c sample cost a b pos step ih =>
    have sub : choices x Z M j f ⊆ events M := filter_subset _ _
    have term (p : G×G) (hp : p ∈ choices x Z M j f) :
        Tendsto (fun t => sample p (u t) t) atTop (nhds (child p v)) := by
      apply ih p hp
      intro N T next count
      have := (b.child a hp).2
      exact lim N T next (by omega)
    simpa only [Retry.mean,mul_zero,zero_add,average] using
      Retry.iterated_limit sub pos 0 (c:=fun p t => sample p (u t) t)
        (pay:=fun p => child p v) term

theorem Truncated.law (run : Truncated x Z m M X d eval c sample cost) (t : ℕ) :
    Moment (fun z : Matching I G × Finset I => Held x Z m z.1 z.2 ∧ z.2.card = X.card+d)
      (sample (fun _ _ => 1) t) (fun u => sample (fun N T => u (N,T)) t) ∧
        sample (fun _ _ => 1) t ≤ 1 := by
  induction run with
  | done a => exact ⟨Moment.point (a:=(_, _)) ⟨a,rfl⟩,le_rfl⟩
  | @next M X j f i P d child c sample cost a b pos step ih =>
    have sub : choices x Z M j f ⊆ events M := filter_subset _ _
    apply Outputs.truncated sub pos (d:=fun p => sample p (fun _ _ => 1) t)
      (E:=fun p u => sample p (fun N T => u (N,T)) t)
    intro p hp
    obtain ⟨law,upper⟩ := ih p hp
    refine ⟨law.weaken ?_,upper⟩
    rintro ⟨N,T⟩ ⟨next,count⟩
    have := (b.child a hp).2
    exact ⟨next,by omega⟩

end ModularGame.Support
