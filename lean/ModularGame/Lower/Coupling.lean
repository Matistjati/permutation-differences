import ModularGame.Lower.Dirty

/-!
# Coupling the binary and the actual process

Each clean name is sampled at its own hole. Other names complete a
bijection of the two sets. The next layout is deterministic given
the selected pair and revealed neighbor. The next real matching uses
the genuine reflected insertion including the tie rule.
-/
open Finset ModularGame.Matching Function
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary
open Action

structure Scene (A I : Type*) (n : ℕ) where
  M : Matching I (ZMod n)
  J : A → ZMod n
  K : Finset A

instance {A I : Type*} {n : ℕ} : Inhabited (Scene A I n) :=
  ⟨⟨empty _ _,fun _ => 0,∅⟩⟩

namespace Scene
variable {A I : Type*} [DecidableEq A] [DecidableEq I] {n : ℕ} [NeZero n]

structure Ready (C : Scene A I n) (x : I → ZMod n) (L : List I) (S : Finset A)
    (R : A → Gap) (σ : Equiv.Perm A) : Prop where
  valid : C.M.Valid x
  fixed : Fixed C.M L
  sub : C.K ⊆ S
  align : Align R C.J C.K σ C.M x false
  bij : Set.BijOn C.J ↑S ↑C.M.holes

def fault (K : Finset A) (e i : I) (p : A × A) := i=e ∨ p.1 ∉ K ∨ p.2 ∉ K
instance (K : Finset A) (e i : I) (p : A × A) : Decidable (fault K e i p) := by
  unfold fault; infer_instance

def successor (R : A → Gap) (σ : Equiv.Perm A) (d : Action A) :=
  updated R d (neighbor d.front d.lose σ)

def order (σ : Equiv.Perm A) (d : Action A) := cut d.front d.lose σ

variable {x : I → ZMod n} {L : List I} {S : Finset A} {R : A → Gap}
    {σ : Equiv.Perm A} {C : Scene A I n} {e i : I} {p : A × A}
    {y : I → Bool}

omit [DecidableEq A] [DecidableEq I] in
theorem Ready.count (q : C.Ready x L S R σ) : S.card = C.M.holes.card := by
  simpa only [Set.ncard_coe_finset] using q.bij.ncard_eq

omit [DecidableEq A] [DecidableEq I] in
theorem Ready.pair (q : C.Ready x L S R σ) (hp : p ∈ S.offDiag) :
    pairAt C.J p ∈ C.M.holes.offDiag := by
  obtain ⟨a,b,c⟩ := mem_offDiag.mp hp
  exact mem_offDiag.mpr ⟨q.bij.1 a,q.bij.1 b,fun e => c (q.bij.2.1 a b e)⟩

/-- A coupled successor with an exact real move and a quantitative
bound on how many clean records can be lost. -/
theorem Ready.advance (q : C.Ready x (i::L) S R σ) (model : Model x y e)
    (circle : Circle S σ) (hp : p ∈ S.offDiag) (cheap : Bool) :
    let d := step R cheap (y i) p
    ∃ B : Scene A I n, B.M = after cheap C.M x i (pairAt C.J p) ∧
      B.Ready x L (S.erase d.lose) (successor R σ d) (order σ d) ∧
      C.K.card ≤ B.K.card + 1 + (if fault C.K e i p then 15 else 0) ∧
      (¬fault C.K e i p → charge cheap C.M x i (pairAt C.J p) = work R d) := by
  let d := step R cheap (y i) p
  let N := after cheap C.M x i (pairAt C.J p)
  have fit : Fits R d (y i) p := step_fits _ _ _ _
  obtain ⟨win,lose,_⟩ := fit.active hp
  have two : 1 < S.card := q.count.symm ▸ q.fixed.two
  have pn : 1 < n := by
    have le := card_le_univ C.M.holes
    rw [ZMod.card] at le
    exact q.fixed.two.trans_le le
  have fresh := q.fixed.fresh i (.head _)
  have atp := q.pair hp
  obtain ⟨okN,runN⟩ := q.fixed.step (cheap:=cheap) q.valid atp
  have cnt : (S.erase d.lose).card = N.holes.card := by
    rw [card_erase_of_mem lose,q.count,runN.count,q.fixed.count,List.length_cons,Nat.add_sub_cancel]
  have pack (K : Finset A) (J : A → ZMod n) (sub : K ⊆ S.erase d.lose)
      (align : Align (successor R σ d) J K (order σ d) N x false) :
      ∃ B : Scene A I n, B.M=N ∧ B.Ready x L (S.erase d.lose)
        (successor R σ d) (order σ d) ∧ B.K=K := by
    obtain ⟨F,ag,bj⟩ := align.assign sub cnt
    exact ⟨⟨N,F,K⟩,rfl,⟨okN,runN,sub,ag,bj⟩,rfl⟩
  by_cases bad : fault C.K e i p
  · have act := orient_pair (cheap:=cheap) atp x i
    let l := orient cheap C.M x i (pairAt C.J p)
    have free : C.M.Free l.1 := mem_holes.mp (mem_offDiag.mp act).1
    obtain ⟨K',sub,hk,ag⟩ := dirty_update (t:=l.2) q.align q.valid model fresh free rfl d
    obtain ⟨B,h,ready,eq⟩ := pack K' C.J (sub.trans (erase_subset_erase _ q.sub)) ag
    refine ⟨B,h,ready,?_,fun no => (no bad).elim⟩
    rw [eq,ite_eq_left bad]
    omega
  · have plain : i ≠ e ∧ p.1 ∈ C.K ∧ p.2 ∈ C.K := by simpa [fault] using bad
    have clean := mem_offDiag.mpr ⟨plain.2.1,plain.2.2,(mem_offDiag.mp hp).2.2⟩
    obtain ⟨w,z,_⟩ := fit.active (show p ∈ C.K.offDiag from clean)
    have tiles := q.align.view (y i)
    obtain ⟨cost,edit⟩ := step_correct cheap (tiles.tile _ plain.2.1) (tiles.tile _ plain.2.2)
      q.valid (model i plain.1) fresh (mem_offDiag.mp atp).2.2 pn
    have ag := (clean_update (q.align.view d.front) w z fit edit circle two q.sub).view false
    obtain ⟨B,h,ready,eq⟩ := pack _ _ (erase_subset_erase _ q.sub) ag
    refine ⟨B,h,ready,?_,fun _ => cost⟩
    rw [eq,card_erase_of_mem z]
    omega

end Scene
end ModularGame.Lower.Binary
