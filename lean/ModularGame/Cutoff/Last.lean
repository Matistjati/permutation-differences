import ModularGame.Cutoff.Early

/-!
# A synchronized early delivery followed by ordinary insertions

For every matching reached by the delivery there is a fixed terminal
pair and an integer cost for finishing. Both are taken from the same
original continuation. No assumption on unreachable matchings is needed.
-/
open Finset
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {x : I → G} {F L w : ℕ} {r : Report} {E : Answers I G}

def Short (x : I → G) (F L w : ℕ) (a : Run (Pair I G)) : Prop :=
  let Z := light univ x F
  ∃ (first : Run (Matching I G)) (reply : Matching I G → Pair I G) (fee : Matching I G → ℕ),
    Acquired x Z w (min F Z.card) (8*L) (2*L) (Matching.empty I G) first ∧
    (∀ Q, EarlyRoute x F L (2*L) w Q → Finished Q x (reply Q).1 (reply Q).2 (fee Q)) ∧
    a = first.bind (fun Q => point (reply Q) (fee Q))

theorem short (run : Outputs.Last x F L w r E) (size : Fintype.card I = Fintype.card G) :
    ∃ b, Short x F L w b ∧ Same (Sums x) ⟨E,r.cost⟩ b := by
  classical
  let _ := finite_matching I G
  obtain ⟨c,cost,done,eval,cut,f,reply,start,_,finish,rfl,rfl⟩ := run
  obtain ⟨a,ok,cmp⟩ := acquire start.1 size (light_cap _ _)
  choose! fee endAt using finish
  let original (Q : Matching I G) : Run (Pair I G) :=
    ⟨fun _ u => u (reply Q),(f Q).cost⟩
  let capped (Q : Matching I G) := point (reply Q) (fee Q)
  refine ⟨a.bind capped,⟨a,reply,fee,ok,(fun Q h => (endAt Q h).1),rfl⟩,?_⟩
  apply cmp.bind (f:=original) (g:=capped)
  intro Q h
  obtain ⟨legal,eq⟩ := endAt Q h
  unfold original
  rw [eq]
  exact single (P:=Sums x) (x:=reply Q) legal.1 (Nat.cast_nonneg (fee Q))

end ModularGame.Cutoff
