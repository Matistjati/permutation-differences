import ModularGame.Outputs.Converge
import ModularGame.Reserve.Output

/-!
# Outputs when early placement is followed by ordinary insertions

A response and its charge are fixed together for every possible
early matching. All cutoffs use these same responses, including
when several earlier histories reach the same matching.
-/
noncomputable section
namespace ModularGame.Outputs
open Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {F L w : ℕ} {r : Report} {E : Answers I G}

def Last (x : I → G) (F L w : ℕ) (r : Report) (E : Answers I G) : Prop :=
  ∃ c cost done eval cut, ∃ (f : Matching I G → Report) (reply : Matching I G → Pair I G),
    Started x F L (2*L) w c cost done eval cut ∧ (∀ Q, (f Q).Limits) ∧
    (∀ Q, EarlyRoute x F L (2*L) w Q →
      ∃ z, Support.Finished Q x (reply Q).1 (reply Q).2 z ∧ f Q = Report.fixed 1 z) ∧
    r = follow c cost eval cut f ∧ E = fun t u => cut (fun Q => u (reply Q)) t

theorem last (run : DirectRun x F L w r) : ∃ E, Last x F L w r E := by
  obtain ⟨a,_,_⟩ := run.output
  let _ : Nonempty (I ≃ G) := ⟨a⟩
  obtain ⟨c,cost,done,eval,cut,f,init,lim,finish,eq⟩ := run
  unfold AppendLast at finish
  choose! p q z solved using finish
  exact ⟨_,c,cost,done,eval,cut,f,fun Q => (p Q,q Q),init,lim,
    fun Q path => ⟨z Q,solved Q path⟩,eq,rfl⟩

theorem Last.run (u : Last x F L w r E) : DirectRun x F L w r := by
  obtain ⟨c,cost,done,eval,cut,f,reply,init,lim,finish,eq,_⟩ := u
  exact ⟨c,cost,done,eval,cut,f,init,lim,
    fun Q path => ⟨(reply Q).1,(reply Q).2,finish Q path⟩,eq⟩

theorem Last.check (u : Last x F L w r E) (size : Fintype.card I = Fintype.card G) :
    Law (fun z => DirectOutput x F L w r z.1 z.2) r.done E ∧ Grows E := by
  have run := u.run
  obtain ⟨c,cost,done,eval,cut,f,reply,init,_,finish,rfl,rfl⟩ := u
  let first : Kernel (Matching I G) := fun t v => cut v t
  let respond : Matching I G → Answers I G := fun Q _ v => v (reply Q)
  have law : Law (EarlyRoute x F L (2*L) w) done first :=
    fun t => init.1.cut_law size (light_cap _ _) t
  have grows : Grows first := fun _ nn => init.1.cut_mono size (light_cap _ _) nn
  have final (Q : Matching I G) (path : EarlyRoute x F L (2*L) w Q) :
      Law (fun z => DirectOutput x F L w (follow c cost eval cut f) z.1 z.2)
        (f Q).done (respond Q) := by
    obtain ⟨z,solved,eq⟩ := finish Q path
    intro t
    rw [eq]
    exact ⟨Support.Moment.point (a:=reply Q) ⟨run,Q,z,path,solved⟩,le_rfl⟩
  exact ⟨law.bind (r:=fun Q => (f Q).done) final,
    grows.bind law (r:=fun Q => (f Q).done) final (fun _ _ => Grows.fixed _)⟩

end ModularGame.Outputs
