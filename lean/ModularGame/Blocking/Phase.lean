import ModularGame.Blocking.Pass
import ModularGame.Blocking.Volume

/-!
# Strict progress in sink distance

The charge adds two passes over the explored arc slots for the
breadth-first scan and initialization of the level network.
-/
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f g : Arc G → ℕ} {k j c goal : ℕ}

namespace Data

def levelGraph (N : Data G) (f : Arc G → ℕ) :=
  (N.explored f).filter (Tight N (N.label f))

def startup (N : Data G) := 4*N.phaseCap+1
def unitCost (N : Data G) := 2*N.horizon+1

theorem layered (N : Data G) (f : Arc G → ℕ) : Layered N (N.label f) (N.levelGraph f) := by
  intro d hd
  obtain ⟨hit,tight⟩ := mem_filter.mp hd
  exact ⟨tight,(mem_filter.mp hit).2.2⟩

theorem cover (h : Sound N k f) :
    Covers N (N.residual f) (N.label f) (N.levelGraph f) := by
  intro u P path a ha
  obtain ⟨ok,tight,_⟩ := path.mem ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.store ok,path.lt ha⟩,tight⟩

theorem distance_pos (N : Data G) (f : Arc G → ℕ) : 0 < N.distance f := by
  by_contra! le
  have reached := reach_near (N:=N) (R:=N.residual f) (u:=sink)
    (le.trans (Nat.zero_le _))
  change Reach N _ (N.distance f) _ at reached
  rw [Nat.eq_zero_of_le_zero le] at reached
  cases reached

end Data

structure Phase (N : Data G) (goal k : ℕ) (f : Arc G → ℕ)
    (j : ℕ) (g : Arc G → ℕ) (c : ℕ) : Prop where
  live : k < goal
  depth : N.distance f ≤ N.horizon
  trace : ∃ b, Pass N (N.label f) goal k f (N.levelGraph f) j g b ∧
    c = 2*(N.explored f).card + b

theorem phase (ok : Sound N k f) (live : k < goal) (depth : N.distance f ≤ N.horizon) :
    ∃ j g c, Phase N goal k f j g c := by
  obtain ⟨j,g,c,p⟩ := pass live.le (N.layered f) (Data.cover ok)
  exact ⟨_,_,_,live,depth,c,p,rfl⟩

structure PhaseBound (N : Data G) (goal k : ℕ) (f : Arc G → ℕ)
    (j : ℕ) (g : Arc G → ℕ) (c : ℕ) : Prop where
  ok : Sound N j g
  lo : k ≤ j
  hi : j ≤ goal
  progress : j=goal ∨ N.distance f < N.distance g
  price : c ≤ N.startup + N.unitCost*(j-k)

theorem Phase.bound (a : Phase N goal k f j g c) (ok : Sound N k f) :
    PhaseBound N goal k f j g c := by
  obtain ⟨b,trace,eq⟩ := a.trace
  have p := trace.bound ok (near_dual N _) (N.layered f) (Data.cover ok)
  refine ⟨p.ok,p.lo,p.hi,p.result.imp_right (fun stuck => raises p.dual a.depth stuck),?_⟩
  have count : (N.levelGraph f).card ≤ (N.explored f).card := card_le_card (filter_subset _ _)
  have pay : (2*N.label f sink+1)*(j-k) ≤ N.unitCost*(j-k) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 a.depth) _)
  have := p.price
  have := ok.local_bound
  unfold Data.startup
  omega

end ModularGame.Blocking
