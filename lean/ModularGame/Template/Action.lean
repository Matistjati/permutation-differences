import ModularGame.Template.Coins

/-!
# Executing one sampled trial

Membership in a dyadic class is unique. The algorithm tests only
the sampled core and, if needed, one scan for the sampled axis.
In particular it need not test the Fourier conditions, global
class sizes, or any of the hypotheses certifying a good axis.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M N : State G} {X B : Finset G}
  {x : Words P M} {z : Seed P M} {i j : ℕ}

abbrev binSet (P : Problem G) (M : State G) (B : Finset G) (x : Words P M) (i : ℕ) :=
  group M P.g B x P.D (quota P M) i

def InBin (P : Problem G) (M : State G) (B X : Finset G)
    (x : Words P M) (z : Seed P M) (i : ℕ) :=
  i < P.w ∧ z.1 ∈ all M x P.D (binSet P M B x i) X

theorem InBin.unique (a : InBin P M B X x z i) (b : InBin P M B X x z j) : i = j :=
  ((mem_filter.mp (mem_records.mp a.2).1).2).symm.trans (mem_filter.mp (mem_records.mp b.2).1).2

abbrev Tested (P : Problem G) (M : State G) (B X : Finset G)
    (x : Words P M) (z : Seed P M) (i : ℕ) :=
  Probed M x P.D (binSet P M B x i) X P.W (pole M.σ z)

theorem tested (P : Problem G) (M : State G) (B X : Finset G)
    (x : Words P M) (z : Seed P M) (i : ℕ) : ∃ S, Tested P M B X x z i S :=
  scan_exists (conflict.symm _ _) (conflict.refl _ _) _ _ _

inductive Act (P : Problem G) (M : State G) (B X : Finset G) (x : Words P M) (z : Seed P M) :
    State G → Prop
  | immediate {Q N} (sub : Q ⊆ range P.D)
      (localOp : Local M N P.g (quota P M) (path M.σ x P.D z.1.1) Q) : Act P M B X x z N
  | noClass (ordinary : ¬ interrupt M B x P.D (quota P M) z.1.1)
      (none : ¬ ∃ i, InBin P M B X x z i) : Act P M B X x z M
  | sparse {i S} (ordinary : ¬ interrupt M B x P.D (quota P M) z.1.1)
      (mem : InBin P M B X x z i) (scan : Tested P M B X x z i S)
      (few : P.debt*(S.card*2^i) < quota P M) : Act P M B X x z M
  | place {i S N c} (mem : InBin P M B X x z i) (scan : Tested P M B X x z i S)
      (many : quota P M ≤ P.debt*(S.card*2^i))
      (done : Batch M N P.g (quota P M) (S.card*2^i) (pole M.σ z) c) : Act P M B X x z N

theorem action (t : Targets P M B) (s : Stock M P.g X P.D x) (z : Seed P M) :
    ∃ N, Act P M B X x z N := by
  by_cases quick : interrupt M B x P.D (quota P M) z.1.1
  · obtain ⟨Q,N,sub,op⟩ := perform (s.available _) t.active quick
    exact ⟨N,.immediate sub op⟩
  by_cases keep : ∃ i, InBin P M B X x z i
  · obtain ⟨i,hi⟩ := keep
    obtain ⟨S,scan⟩ := tested P M B X x z i
    rcases lt_or_ge (P.debt*(S.card*2^i)) (quota P M) with few|many
    · exact ⟨M,.sparse quick hi scan few⟩
    obtain ⟨N,c,batch⟩ := Probed.execute scan s t.active (Inputs.suitable (M:=M) (B:=B) (x:=x) (D:=P.D) (r:=quota P M) (g:=P.g) i)
    exact ⟨N,.place hi scan many batch⟩
  exact ⟨M,.noClass quick keep⟩

def pause (P : Problem G) (M N : State G) :=
  M.error P.g ≤ P.L*P.debt*(M.error P.g-N.error P.g)

theorem paid {u : ℕ} (alive : P.L < M.error P.g) (drop : N.error P.g+u ≤ M.error P.g)
    (many : quota P M ≤ P.debt*u) : pause P M N :=
  calc
    _ ≤ quota P M * P.L := (quota_bounds alive).2.1
    _ ≤ P.debt*u*P.L := Nat.mul_le_mul_right _ many
    _ = P.L*P.debt*u := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem pause.drop (p : pause P M N) (alive : P.L < M.error P.g) :
    N.error P.g < M.error P.g := by
  by_contra! h
  unfold pause at p
  rw [Nat.sub_eq_zero_of_le h,mul_zero] at p
  omega

structure Safe (P : Problem G) (M N : State G) (X : Finset G) : Prop where
  ok : Within P N
  mono : N.error P.g ≤ M.error P.g
  again : ¬ pause P M N → Ready P N X ∧ unused N = unused M

theorem Act.safe (q : Ready P M X) (alive : P.L < M.error P.g)
    (s : Stock M P.g X P.D x) (op : Act P M B X x z N) :
    Safe P M N X ∧ (prize P M B X x z → N.error P.g < M.error P.g) := by
  have hold : Safe P M M X := ⟨q.ok,le_rfl,fun _ => ⟨q,rfl⟩⟩
  have rp := (quota_bounds alive).1
  have dp := P.debtPos
  cases op with
  | immediate sub done =>
    obtain ⟨u,up,imp⟩ := done.step
    have ok := q.ok.after alive imp
    have le := imp.progress
    refine ⟨⟨ok,by omega,fun cont => ?_⟩,fun _ => by omega⟩
    have same := imp.holes
    rcases lt_or_eq_of_le same with lt|eq
    · exact (cont (paid alive (imp.charge lt).2 (Nat.le_mul_of_pos_left _ dp))).elim
    exact ⟨⟨ok,Held.local_step (a:=z.1.1) s sub done,q.size⟩,done.preserve eq⟩
  | noClass quick out =>
    refine ⟨hold,fun win => ?_⟩
    obtain ⟨i,hi,mem,_⟩ := Or.resolve_left win quick
    exact (out ⟨i,hi,mem⟩).elim
  | sparse quick mem scan few =>
    refine ⟨hold,fun win => ?_⟩
    obtain ⟨i,hi,hit,full⟩ := Or.resolve_left win quick
    obtain rfl := mem.unique (j:=i) ⟨hi,hit⟩
    exact (not_le.mpr few (full _ scan)).elim
  | @place i S N c _ _ many done =>
    have rich : quota P M ≤ P.debt*min (S.card*2^i) (quota P M) := by
      rcases le_total (S.card*2^i) (quota P M) with le|le
      · rw [min_eq_left le]; exact many
      rw [min_eq_right le]
      exact Nat.le_mul_of_pos_left _ dp
    have stop := paid alive done.progress.progress rich
    exact ⟨⟨q.ok.after alive done.progress,(stop.drop alive).le,fun h => (h stop).elim⟩,
      fun _ => stop.drop alive⟩

end ModularGame.Template

