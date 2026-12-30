import ModularGame.Ranks.Bisection

/-!
# A schedule with bisection in the actual ladder order

Every batch records the target obtained by reading prefixes of the
current pair histogram, along with the number of prefix entries read.
The extra allowance is bounded by an absolute multiple of the
ordinary elementary schedule charge.
-/
open Finset
noncomputable section
namespace ModularGame.Ranked
open Convolution

variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]
  {h c : ℕ} {L : Ladder G h c} {x : I → G} {m k : ℕ} {w : Window x m k}
  {C : Finset I} {P R : Finset G} {M N : Matching I G}
  {d b l z u : ℕ}

/-- A block of successive bisections. The terminal annotation charges
one entry per prefix read. -/
inductive Passes (L : Ladder G h c) (R : Finset G) (w : Window x m k) :
    Matching I G → Finset I → Finset G → Matching I G → ℕ → ℕ → ℕ → ℕ → Prop
  | stop {M : Matching I G} {C : Finset I} {P : Finset G}
      (done : ¬Active k P) : Passes L R w M C P M 0 0 0 0
  | step {M N : Matching I G} {C : Finset I} {P : Finset G} {B : Finset (Triple I G)}
      {d b l u v : ℕ}
      (active : Active k P) (plan : Planned L w C P R)
      (found : locate L R x C (table L P) = (w.target C P,v))
      (scan : Scan (w.accept C P) C P B)
      (rest : Passes L R w (Matching.runBatch x (w.axis C P) M B.toList)
        (C \ indices B) (P \ slots B) N d b l u) :
      Passes L R w M C P N (B.card + d) (1 + b)
        (M.batchWork x (w.axis C P) B + l) (v+u)

theorem Passes.rounds (p : Passes L R w M C P N d b l u) :
    Rounds w M C P N d b l := by
  induction p with
  | stop done => exact .stop done
  | step active _ _ scan _ ih => exact .step active scan ih

theorem passes (run : Rounds w M C P N d b l) (plan : Planned L w C P R) :
    ∃ u, Passes L R w M C P N d b l u := by
  induction run with
  | stop done => exact ⟨_, .stop done⟩
  | @step M N C P B d b l active scan _ ih =>
    obtain ⟨u,tail⟩ := ih (plan.mono sdiff_subset sdiff_subset)
    have found : locate L R x C (table L P) =
        (w.target C P,(locate L R x C (table L P)).2) := Prod.ext plan.target rfl
    exact ⟨_,.step active plan found scan tail⟩

theorem Passes.reads (p : Passes L R w M C P N d b l u)
    (pm : 0 < m) (hk : k = blockSize (Fintype.card G) m) (ck : C.card ≤ k) :
    u ≤ 1344 * (b * Fintype.card G) := by
  induction p with
  | stop _ => simp
  | @step M N C P B d b l u v _ _ found _ _ ih =>
    have next := ih ((card_le_card sdiff_subset).trans ck)
    have cost := locate_reads L pm (ck.trans hk.le) R x (table L P)
    rw [found] at cost
    rw [add_mul,one_mul,mul_add]
    exact Nat.add_le_add cost next

variable [Fintype I]

/-- One ladder for the whole computation. The first three numerical
annotations are path cost, ordinary schedule charge and prefix reads. -/
inductive Run (L : Ladder G h c) (x : I → G) :
    Matching I G → Matching I G → ℕ → ℕ → ℕ → Prop
  | tail {M N : Matching I G} {l : ℕ}
      (small : M.pending.card ≤ 2 ∨ M.pending.card ≤ (Fintype.card G).sqrt)
      (exe : Matching.Exec x M N l) (last : N.pending.card = 1) :
      Run L x M N l (Fintype.card G + M.pending.card + l) 0
  | block {M N K : Matching I G} {m k : ℕ} {w : Window x m k} {C : Finset I} {P R : Finset G}
      {d b l z f u v : ℕ}
      (start : M.pending.card = m) (three : 3 ≤ m) (large : (Fintype.card G).sqrt < m)
      (hk : k = blockSize (Fintype.card G) m)
      (hc : C ⊆ M.pending) (hp : P ⊆ M.holes) (cc : C.card = k) (cp : P.card = k)
      (plan : Planned L w C P R) (run : Passes L R w M C P N d b l u)
      (rest : Run L x N K f z v) :
      Run L x M K (l+f) (charge (Fintype.card G) k w.levels d b l + z) (u+v)

theorem Run.schedule (p : Run L x M N l z u) : Schedule x M N l z := by
  induction p with
  | tail small exe last => exact .tail small exe last
  | block start three large hk hc hp cc cp plan run _ ih =>
    exact .block start three large hk hc hp cc cp plan.fits run.rounds ih

theorem Run.reads (p : Run L x M N l z u) : u ≤ 1344*z := by
  induction p with
  | tail => exact Nat.zero_le _
  | @block M N K m k w C P R d b l z f u v _ three _ hk _ _ cc _ _ run _ ih =>
    have le : b*Fintype.card G ≤ charge (Fintype.card G) k w.levels d b l := by
      unfold charge
      rw [mul_add b, mul_add b]
      omega
    rw [mul_add]
    exact Nat.add_le_add ((run.reads (by omega) hk cc.le).trans (Nat.mul_le_mul_left _ le)) ih


theorem Run.base (p : Run L x M N l z u) : Fintype.card G ≤ z := by
  cases p with
  | tail => omega
  | block => unfold charge; omega

/-- Produce actual ranked blocks by reusing the generic maximal scans
and their termination argument. -/
theorem run (L : Ladder G h c) (size : Fintype.card I = Fintype.card G)
    {M : Matching I G} (ok : M.Valid x) (pos : 0 < M.pending.card) : ∃ N l z u, Run L x M N l z u := by
  by_cases small : M.pending.card ≤ 2 ∨ M.pending.card ≤ (Fintype.card G).sqrt
  · obtain ⟨N,l,exe,last,_⟩ := Matching.tail_run ok size pos
    exact ⟨N,l,_,0,.tail small exe last⟩
  have three : 3 ≤ M.pending.card := by omega
  have large : (Fintype.card G).sqrt < M.pending.card := by omega
  have mn : M.pending.card ≤ Fintype.card G := (card_le_univ _).trans size.le
  let k := blockSize (Fintype.card G) M.pending.card
  have pk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (size_two mn three)
  obtain ⟨C,hc,P,hp,cc,cp,R,w,plan⟩ :=
    window L x M.pending M.holes rfl (ok.pending_holes size).symm three (rfl : k = _)
  obtain ⟨N,d,b,l,steps⟩ := rounds_exist M plan.fits pos pk (by omega) cc.le
  obtain ⟨u,pass⟩ := passes steps plan
  obtain ⟨exe,shrink,half,_⟩ := steps.block ok mn rfl three rfl hc hp cc cp plan.fits
  obtain ⟨K,f,z,v,tail⟩ := run L size (exe.valid ok) (by omega)
  exact ⟨K,_,_,_,.block rfl three large rfl hc hp cc cp plan pass tail⟩
termination_by M.pending.card
decreasing_by exact shrink

/-- The extra prefix reads and the charge for building the ladder
preserve the elementary bound. The two permutations extend the
matching produced by the search. -/
theorem Run.complete (p : Run L x (Matching.empty I G) N l z u)
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    Schedule x (Matching.empty I G) N l z ∧ Matching.Exec x (Matching.empty I G) N l ∧
    N.pending.card = 1 ∧ l ≤ z ∧ u ≤ 1344*z ∧
    ((c+z+u : ℕ) : ℝ) ≤ 1294000000 * (Fintype.card G : ℝ) * √(Fintype.card G : ℝ) ∧
    ∃ a b : I ≃ G, (∀ i, x i = a i + b i) ∧
      ∀ i ∈ N.used, a i = N.dest x i ∧ b i = -N.src i := by
  have s := p.schedule
  obtain ⟨exe,last,le,bound⟩ := s.initial size
  refine ⟨s,exe,last,le,p.reads,?_,s.complete size zero⟩
  have factor : c+z+u ≤ 1347*z := by
    have := L.sizes.2
    have := p.base
    have := p.reads
    omega
  have scale : ((c+z+u : ℕ) : ℝ) ≤ 1347*(z : ℝ) := by exact_mod_cast factor
  linarith [Nat.cast_nonneg (α := ℝ) z]

/-- Deterministic finite-abelian construction with the same ladder
throughout, explicit pair-table queries and total charge including
prefix reads. -/
theorem elementary (size : Fintype.card I = Fintype.card G) (x : I → G)
    (zero : ∑ i, x i = 0) :
    ∃ h c, ∃ L : Ladder G h c, ∃ N l z u, Run L x (Matching.empty I G) N l z u ∧
      Schedule x (Matching.empty I G) N l z ∧ Matching.Exec x (Matching.empty I G) N l ∧
      N.pending.card = 1 ∧ l ≤ z ∧ u ≤ 1344*z ∧
      ((c+z+u : ℕ) : ℝ) ≤ 1294000000 * (Fintype.card G : ℝ) * √(Fintype.card G : ℝ) ∧
      ∃ a b : I ≃ G, (∀ i, x i = a i + b i) ∧
        ∀ i ∈ N.used, a i = N.dest x i ∧ b i = -N.src i := by
  obtain ⟨h,c,⟨L⟩⟩ := ladder G
  have pos : 0 < (Matching.empty I G).pending.card := by
    rw [Matching.empty_pending,card_univ,size]
    exact Fintype.card_pos
  obtain ⟨N,l,z,u,p⟩ := run L size (Matching.empty_valid x) pos
  exact ⟨h,c,L,N,l,z,u,p,p.complete size zero⟩

end ModularGame.Ranked
