import ModularGame.Outputs.Walk

/-!
# Sampling the pool and restarting the entire attempt

The completion probability of a finite attempt depends on the cutoff,
so the accepted output distribution can change with it. We use limits
for all tests instead of requiring a monotone sequence of output laws.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Outputs
open Support Reserve

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I] {x : I → G}
  {S : Finset G} {T w Λ L M F : ℕ} {k : Kit I}
  {h : Setup x S T w Λ L M F} {r : Report} {E : Answers I G}

def Pool (h : Setup x S T w Λ L M F) (k : Kit I)
    (r : Report) (E : Answers I G) :=
  ∃ (pk : Reserve.Packed x univ S (Fintype.card G) M F L w Λ k)
      (f : Finset I → Report) (g : Finset I → Answers I G),
    (∀ D, D ⊆ k.pop → D.card = poolSize F L w → Sampled h k D (f D) (g D)) ∧
    r = Report.mix (Long.samplePool k.pop (poolSize F L w) pk.start).next f ∧
    E = thenDraw (fun _ => (Long.samplePool k.pop (poolSize F L w) pk.start).next) g

theorem pool (run : UsingKit h k r) : ∃ E, Pool h k r E := by
  classical
  obtain ⟨p,f,all,eq⟩ := run
  choose! g choices using (fun X sub len => sampled (all X sub len))
  exact ⟨_,p,f,g,choices,eq,rfl⟩

theorem Pool.used (run : Pool h k r E) : UsingKit h k r := by
  obtain ⟨p,f,_,all,eq,_⟩ := run
  exact ⟨p,f,fun X sub len => (all X sub len).sample,eq⟩

theorem Pool.check (run : Pool h k r E) :
    Law (fun z => WalkOutput h k r z.1 z.2) r.done E ∧ Grows E := by
  classical
  obtain ⟨pk,f,g,all,rfl,rfl⟩ := run
  let D := Long.samplePool k.pop (poolSize F L w) pk.start
  have law := restrict_positive D.moment
  apply bind_grows (r:=fun X => (f X).done) (fixed_law law le_rfl) (Grows.fixed D.next)
  rintro X ⟨⟨sub,len⟩,draw⟩
  have sample := all X sub len
  obtain ⟨out,next⟩ := sample.check
  refine ⟨out.withMass.weaken _ ?_,next⟩
  rintro z ⟨⟨y,Q,load,cont,route,s,tail,path,stop⟩,j,pos⟩
  exact ⟨pk,f,X,y,Q,s,tail,fun X b n => (all X b n).sample,rfl,draw,sub,len,
    sample.positive z pos,load,cont,route,path,stop⟩

theorem Pool.restarted (run : Pool h k r E) :
    Law (fun z => WalkOutput h k r z.1 z.2) r.retry.done (retry r.done E) ∧
    Settles (retry r.done E) := by
  obtain ⟨law,up⟩ := run.check
  obtain ⟨⟨lim,_,_,hi,_⟩,lo⟩ := run.used.check
  exact ⟨law.retry,(up.settles law).retry lim.2 lo hi⟩

end ModularGame.Outputs
