import ModularGame.Reserve.Attempt
import ModularGame.Support.Process

/-!
# The branch ending after early placement

A first phase stopping with 2L holes needs neither substituted
labels nor middle blocks. Every one of its possible outputs can
be finished by ordinary insertions.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {Q : Matching I G}
  {F L T w Λ M : ℕ} {r : Report}

def AppendLast (x : I → G) (Q : Matching I G) (r : Report) :=
  ∃ (a b : I ≃ G) (z : ℕ), Support.Finished Q x a b z ∧ r = Report.fixed 1 z

def DirectRun (x : I → G) (F L w : ℕ) (r : Report) :=
  Continue x F L (2*L) w (AppendLast x) r

def directCap (n L w : ℕ) : ℝ := earlyPrice n L w + (2*L*n:ℕ)

theorem direct_exists (h : Size (Fintype.card G) T w Λ L M F)
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (many : Fintype.card G ≤ 4*(light univ x F).card) (short : startHoles F L ≤ 2*L) :
    ∃ r, DirectRun x F L w r := by
  have stop := Size.initial_floor (L:=L) (F:=F)
  have wp := h.wp
  have init := early size h.big (by omega) (by omega : Fintype.card G ≤ 8*(light univ x F).card)
    h.fp (h.initial_num.trans (Nat.mul_le_mul_right L short))
    (stop.trans h.start_cap)
  apply init.extend size
  intro Q route
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := init
  obtain ⟨ok,_,holes⟩ := all Q route
  obtain ⟨a,b,c,finish⟩ := Support.finish size zero ok (by rw [holes]; have := h.lp; omega)
  exact ⟨_,⟨a,b,c,finish,rfl⟩,Report.fixed_limits _ _⟩

theorem DirectRun.check (run : DirectRun x F L w r)
    (size : Fintype.card I = Fintype.card G) :
    Solves x r (directCap (Fintype.card G) L w) := by
  obtain ⟨c,cost,done,eval,cut,f,init,lim,cases,eq⟩ := run
  have law := init.2.2.2.2.1
  have full (Q : Matching I G) (route : EarlyRoute x F L (2*L) w Q) (z : Report)
      (a : AppendLast x Q z) :
      ValidReport x z (↑(2*L*Fintype.card G:ℕ)) True := by
    obtain ⟨p,q,m,finish,rfl⟩ := a
    obtain ⟨ok,pending⟩ := Partial.Route.result route size (light_cap _ _) (empty_valid _)
    have holes := (ok.pending_holes size).symm.trans pending
    have low := finish.2.1
    rw [holes] at low
    refine ⟨Report.fixed_limits _ _,Nat.cast_le.mpr low,zero_le_one,le_rfl,fun _ => ?_,
      fun _ => ⟨p,q,finish.1⟩⟩
    change (1:ℝ)/2 ≤ 1
    norm_num
  have check := init.followed size lim (fun Q route => full Q route _ (cases Q route))
  have chance : r.chance = 1 := by
    rw [eq]
    apply Report.mix_chance (f:=f) law
    intro Q route
    obtain ⟨_,_,_,_,z⟩ := cases Q route
    rw [z]
    rfl
  rw [← eq] at check
  exact ⟨check.1,chance,check.2.1,check.2.2.2.2.2 (by rw [chance]; norm_num)⟩

end ModularGame.Reserve
