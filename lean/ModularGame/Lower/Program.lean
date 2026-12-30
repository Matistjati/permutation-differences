import ModularGame.Lower.Clock

/-!
# Fourteen pairs of reflections

Each instruction performs a query at h−y or h−2y followed by a fixed
permutation. The same program is used for both cyclic encodings.
-/
open Finset Function
noncomputable section
namespace ModularGame.Lower

variable {P k q : ℕ} {U : Finset (ZMod P)} {B : Board U q}

def tagEdit (b : ZMod P → Equiv.Perm Tag) : Equiv.Perm (Bank P k) where
  toFun w := ((w.1.1,b w.1.1 w.1.2),w.2)
  invFun w := ((w.1.1,(b w.1.1).symm w.1.2),w.2)
  left_inv := by rintro ⟨⟨y,j⟩,z⟩; simp
  right_inv := by rintro ⟨⟨y,j⟩,z⟩; simp

structure Stage (P k : ℕ) where
  twice : Bool
  query : ZMod P → Equiv.Perm Tag
  post : Equiv.Perm (Bank P k)

def times {R : Type*} [Semiring R] (b : Bool) (x : R) := if b then 2*x else x

def Stage.run (S : Stage P k) (h : ZMod P) (w : Bank P k) : Bank P k :=
  S.post ((w.1.1,S.query (h - times S.twice w.1.1) w.1.2),w.2)

abbrev St := ZMod 14
abbrev Program (P k : ℕ) := St → Stage P k

def idle : Stage P k := ⟨false,fun _ => Equiv.refl _,Equiv.refl _⟩

def testB (U : Finset (ZMod P)) (s : Bool) (post : Equiv.Perm (Bank P k)) : Stage P k :=
  ⟨false,fun u => gateB s (decide (u ∈ U)),post⟩

def testC (s : Bool) (post : Equiv.Perm (Bank P k)) : Stage P k :=
  ⟨true,fun u => gateA s (decide (side u = s)),post⟩

def program (C : Clock B k) (i : St) : Stage P k :=
  let A (s) := tagEdit (k:=k) (fun u => gateA s (decide (u ∈ U)))
  match i.val with
  | 0 => idle
  | 1 => testC false (Equiv.refl _)
  | 2 | 3 | 5 => testB U false (A false)
  | 4 => testC false (A false)
  | 6 => testB U false (Equiv.refl _)
  | 7 => testC true (Equiv.refl _)
  | 8 | 9 | 11 => testB U true (A true)
  | 10 => testC true (A true)
  | 12 => testB U true C.tick
  | _ => idle

def runPrefix (f : Program P k) (h : ZMod P) (w : Bank P k) : ℕ → Bank P k
  | 0 => w
  | i+1 => (f (i : St)).run h (runPrefix f h w i)

@[simp] theorem program_zero (C : Clock B k) : program C 0 = idle := rfl
@[simp] theorem program_last (C : Clock B k) : program C 13 = idle := rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem program_run (C : Clock B k) (h : ZMod P) (w : Bank P k) :
    runPrefix (program C) h w 14 = C.jump h w := by
  obtain ⟨⟨y,j⟩,z⟩ := w
  simp only [Clock.jump,← six_both]
  rfl

/-- The properties of an embedding used by the return argument. -/
structure Realizes {A : Type*} (H : A → Prop) (F : A → A) (E : St → Bank P k → A)
    (f : Program P k) (h : ZMod P) : Prop where
  pair : ∀ i w, F (F (E i w)) = E (i+1) ((f i).run h w)
  odd : ∀ i w, ¬ H (F (E i w))
  even : ∀ i w, i ≠ 0 → ¬ H (E i w)

namespace Realizes
variable {A : Type*} {H : A → Prop} {F : A → A} {E : St → Bank P k → A}
    {f : Program P k} {h : ZMod P}

theorem pairs (R : Realizes H F E f h) (w : Bank P k) (j : ℕ) :
    F^[2*j] (E 0 w) = E j (runPrefix f h w j) := by
  induction j with
  | zero => simp [runPrefix]
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm (2*i),iterate_add_apply,ih,iterate_succ_apply',
      iterate_one,R.pair,Nat.cast_succ,runPrefix]

theorem interior (R : Realizes H F E f h) (w : Bank P k) :
    Avoid F H (E 0 w) 28 := by
  intro m pos lt
  have cases : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
  rcases cases with eq | eq
  · have ne : ((m/2 : ℕ) : St) ≠ 0 := by
      intro e
      have v := ZMod.val_natCast_of_lt (by omega : m/2 < 14)
      rw [e,ZMod.val_zero] at v
      omega
    rw [eq,R.pairs]
    exact R.even _ _ ne
  · rw [eq,iterate_succ_apply',R.pairs]
    exact R.odd _ _

theorem delay [NeZero P] [NeZero q] {t : ℕ} {C : Clock B k}
    (R : Realizes H F E (program C) h)
    (ρ : ZMod k →+* ZMod t) (base : ∀ w, H (E 0 w) → Marked U ρ w)
    (sidon : UniqueSums U) (x : U) (act : active U h x) (z : ZMod k) (start : ρ z = 0) :
    Avoid F H (E 0 ((x.val,0),z)) (28*((q+2)*t)) := by
  refine (C.delay sidon x act ρ z start).expand (E 0) (by decide) ?_ R.interior base
  intro w
  rw [show 28 = 2*14 from rfl, R.pairs,program_run]
  rfl

end Realizes
end ModularGame.Lower
