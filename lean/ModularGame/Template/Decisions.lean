import ModularGame.Template.Local
import ModularGame.Hierarchy.Canonical

/-!
# A fixed local decision rule

Build the binary path decomposition once for a trajectory. A marked
closed block can be used immediately. Otherwise every marked step is
in the remaining path. Each decision uses only that trajectory.
-/
open Finset
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M : State G} {D r : ℕ} {x : I → ℕ → G} {g : G → ℕ}
  {B : Finset G} {a : Core I G}

def interrupt (M : State G) (B : Finset G) (x : I → ℕ → G) (D r : ℕ) (a : Core I G) :=
  let p := path M.σ x D a
  let k := Nat.log 2 D+1
  let t := canonical D p 0 k
  0 < visits M.σ x D B a ∧
  (a.2 ∉ M.S ∨ r ≤ visits M.σ x D B a ∨
    ∃ i ≤ k, ∃ Q ∈ t.row i, 0 < weight (visit B p) Q)

theorem decide_path :
    let p := path M.σ x D a
    let k := Nat.log 2 D+1
    let t := canonical D p 0 k
    (∃ i ≤ k, ∃ Q ∈ t.row i, 0 < weight (visit B p) Q) ∨
      (t.pass ⊆ range D ∧ (∃ b, Path p (head p) a.2 b t.pass) ∧
        weight (visit B p) t.pass = visits M.σ x D B a) := by
  intro p k t
  have size : D ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le
  have run : Build D p 0 k t := canonical_build (padded_trajectory M.σ (x a.1) D a.2) 0 k
  by_cases some : ∃ i ≤ k, ∃ Q ∈ t.row i, 0 < weight (visit B p) Q
  · exact Or.inl some
  have none (i : ℕ) (hi : i ∈ range (k+1)) :
      total (t.row i) (weight (visit B p)) = 0 := by
    rw [← lookup_sum]
    apply sum_eq_zero
    intro j hj
    exact Nat.eq_zero_of_not_pos fun pos => some
      ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),_,lookup_mem (mem_range.mp hj),pos⟩
  have account := run.account (visit B p)
  have sub := run.sub
  rw [segment_root size] at account sub
  rw [sum_eq_zero none,zero_add] at account
  exact Or.inr ⟨sub,⟨_,run.path⟩,account⟩

theorem perform (supply : Deficit M g (x a.1) D) (active : B ⊆ M.active g r)
    (quick : interrupt M B x D r a) : Immediate M g x D r a := by
  let p := path M.σ x D a
  let k := Nat.log 2 D+1
  let t := canonical D p 0 k
  have size : D ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le
  have run : Build D p 0 k t := canonical_build (padded_trajectory M.σ (x a.1) D a.2) 0 k
  rcases decide_path (M:=M) (B:=B) (x:=x) (D:=D) (a:=a) with first|last
  · obtain ⟨i,hi,Q,hQ,hit⟩ := first
    obtain ⟨closed,sub,_⟩ := run.locality hi hQ
    rw [segment_root size] at sub
    exact immediate supply active sub hit (Or.inl closed)
  obtain ⟨sub,route,weight_eq⟩ := last
  obtain ⟨pos,early⟩ := quick
  rcases early with free|high|⟨i,hi,Q,hQ,hit⟩
  · rw [← weight_eq] at pos
    exact immediate supply active sub pos (.inr ⟨.inl free,route⟩)
  · rw [← weight_eq] at pos high
    exact immediate supply active sub pos (.inr ⟨.inr high,route⟩)
  obtain ⟨closed,sub',_⟩ := run.locality hi hQ
  rw [segment_root size] at sub'
  exact immediate supply active sub' hit (Or.inl closed)

theorem continue_path (hit : 0 < visits M.σ x D B a)
    (bad : ¬interrupt M B x D r a) : Remains M B x D r a := by
  have old : a.2 ∈ M.S := Classical.byContradiction fun free => bad ⟨hit,.inl free⟩
  have low : visits M.σ x D B a < r := lt_of_not_ge fun high => bad ⟨hit,.inr (.inl high)⟩
  have path := (decide_path (M:=M) (B:=B) (x:=x) (D:=D) (a:=a)).resolve_left
    fun h => bad ⟨hit,.inr (.inr h)⟩
  exact ⟨old,low,_,path⟩

end ModularGame.Template
