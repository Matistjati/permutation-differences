import ModularGame.PrefixReserve
import ModularGame.LimitedBlend

/-!
# Realizing an arbitrary long initial list

Each mathematical trace constructs a partial matching with the given
labels. It counts preparation and insertion lookups and includes
the explicit merge-tree charges if blending was used. The result
requires no sum condition on this initial list.
-/
open Finset
noncomputable section
namespace ModularGame.Block
open Matching Few Levels

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w L b A t : ℕ}

inductive Start (x : I → G) (X : Finset I) : Matching I G → ℕ → Prop
  | pairs {M : Matching I G} {z : ℕ} (run : Exec x (empty I G) M z) : Start x X M z
  | blend {M : Matching I G} {z : ℕ} (run : Blend.Repaired x X M z) : Start x X M z

def initialCost (n L : ℕ) := L*n + Blend.repairCost n L

def totalCost (n L A w : ℕ) :=
  initialCost n L + 8*w*unitCost n w (2*A*L)

theorem start (size : Fintype.card I + b = Fintype.card G) (bp : 0 < b)
    (le : t ≤ Fintype.card I)
    (cases : Fintype.card G ≤ L*t ∨ ((pref x t)ᶜ.image x).card < L) :
    ∃ M c, Start x (pref x t)ᶜ M c ∧ M.Valid x ∧ M.pending = pref x t ∧
      c ≤ initialCost (Fintype.card G) L := by
  have count : (pref x t)ᶜ.card + t = Fintype.card I := by
    rw [card_compl,pref_card,min_eq_left le,Nat.sub_add_cancel le]
  have lt : (pref x t)ᶜ.card < Fintype.card G := by omega
  rcases cases with wide | few
  · have full : Fintype.card G ≤ L * (Fintype.card G-(pref x t)ᶜ.card) :=
      wide.trans (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨M,c,run,ok,used,work⟩ := initial_run x _ lt full
    exact ⟨M,c,.pairs run,ok,by rw [pending,used,compl_compl],
      work.trans (Nat.le_add_right _ _)⟩
  · obtain ⟨M,c,run,ok,used,work⟩ := Blend.complete_partial x _ few lt
    exact ⟨M,c,.blend run,ok,by rw [pending,used,compl_compl],
      work.trans (Nat.le_add_left _ _)⟩

def Program (x : I → G) (L A w : ℕ) (N : Matching I G) (z : ℕ) :=
  ∃ M t i c k, Start x (pref x t)ᶜ M i ∧ M.Valid x ∧ M.pending = pref x t ∧
    Schedule x w (2*A*L) t M N k c ∧ k ≤ 8*w ∧ z = i+c

theorem full (size : Fintype.card I + b = Fintype.card G)
    (base : Base (Fintype.card G) L b (univ.image x).card A)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) :
    ∃ N z, Program x L A w N z ∧ N.Valid x ∧ N.used = univ ∧
      z ≤ totalCost (Fintype.card G) L A w := by
  have bp := base.holes
  have ap := base.factor
  have lp := base.positive
  obtain ⟨t,le,control,cases⟩ := reserve base
  obtain ⟨M,i,first,ok,left,setup⟩ := start size (by omega) le cases
  obtain ⟨N,k,c,rest,valid,all,count,work⟩ :=
    schedule ok size base.holes big wl (by positivity) control le le_rfl left
  have h := count.trans (credit_bound (by omega : 0 < w) (by omega : t ≤ 2^w) _)
  have limit : k ≤ 8*w := by
    have e : (k:ℝ) ≤ 8*w := by push_cast at h; linarith
    exact_mod_cast e
  exact ⟨N,i+c,⟨M,t,i,c,k,first,ok,left,rest,limit,rfl⟩,valid,all,
    Nat.add_le_add setup (work.trans (Nat.mul_le_mul_right _ limit))⟩

omit [Fintype I] [DecidableEq G] [Fintype G] in
theorem lift_valid {X : Finset I} {M : Matching (↥X) G}
    (ok : M.Valid (fun i => x i.val)) (all : M.used = univ) :
    ∃ N : Matching I G, N.Valid x ∧ N.used = X ∧ ∀ i : ↥X, N.src i.val = M.src i := by
  let N : Matching I G := ⟨X,fun i => if h : i ∈ X then M.src ⟨i,h⟩ else 0⟩
  have e (i : ↥X) : N.src i.val = M.src i := by simp [N,i.property]
  have mem (i : ↥X) : i ∈ M.used := by rw [all]; exact mem_univ _
  refine ⟨N,⟨?_,?_⟩,rfl,e⟩
  · intro i hi j hj eq
    have a := e ⟨i,hi⟩
    have b := e ⟨j,hj⟩
    exact congrArg Subtype.val (ok.left (mem _) (mem _) (a.symm.trans (eq.trans b)))
  · intro i hi j hj eq
    have a (k : ↥X) : N.dest x k.val = M.dest (fun i => x i.val) k := by
      rw [dest,e]
      rfl
    exact congrArg Subtype.val (ok.right (mem _) (mem _)
      ((a ⟨i,hi⟩).symm.trans (eq.trans (a ⟨j,hj⟩))))

def Realized (x : I → G) (X : Finset I) (L A w : ℕ) (N : Matching I G) (z : ℕ) :=
  ∃ M : Matching (↥X) G, Program (fun i => x i.val) L A w M z ∧
    M.Valid (fun i => x i.val) ∧ M.used = univ ∧ N.used = X ∧
      ∀ i : ↥X, N.src i.val = M.src i

omit [Fintype I] in
theorem realize {X : Finset I} (size : X.card + b = Fintype.card G)
    (base : Base (Fintype.card G) L b (X.image x).card A)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) :
    ∃ N z, Realized x X L A w N z ∧ N.Valid x ∧ N.used = X ∧
      z ≤ totalCost (Fintype.card G) L A w := by
  have e : (univ : Finset ↥X).image (fun i => x i.val) = X.image x := by
    ext d
    simp
  have support : Base (Fintype.card G) L b
      ((univ : Finset ↥X).image (fun i => x i.val)).card A := by rwa [e]
  obtain ⟨M,z,run,ok,all,cost⟩ := full (by rwa [Fintype.card_coe]) support big wl
  obtain ⟨N,valid,used,same⟩ := lift_valid ok all
  exact ⟨N,z,⟨M,run,ok,all,used,same⟩,valid,used,cost⟩

end ModularGame.Block
