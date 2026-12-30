import ModularGame.Blocking.Process
import ModularGame.Blocking.Half

/-!
# The cost of online path extraction

Each backwards move spends one gate. A stack deletion can only
reduce the subsequent visit count, and each pop is charged against
a previous push. In particular no array of unsimplified walks is
needed. The trace has a single live stack of at most |G| entries.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking.Streaming
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {σ : Equiv.Perm G} {T : Finset G} {s g b : G → ℕ} {u : G × G → ℕ}
  {z : Option (Journey T σ)} {Q : Multiset (Journey T σ)} {t p : ℕ}

def Account (s g b : G → ℕ) (z : Option (Journey T σ)) (Q : Multiset (Journey T σ))
    (t p : ℕ) : Prop :=
  t ≤ ∑ v, g v ∧ (∀ w ∈ Q, Simple w) ∧ (∀ v, starts Q v=s v) ∧
  match z with
  | none => (∀ v, ends Q v ≤ b v) ∧ (∀ v, visits Q v ≤ g v) ∧ cost Q+p ≤ t
  | some w => (∀ v, ends Q v+Flow.Split.delta w.start v ≤ b v+Flow.Split.delta w.finish v) ∧
      (∀ v, visits Q v+Flow.Split.delta w.start v ≤ g v+w.visits v) ∧ cost Q+p+1 ≤ t+w.length

theorem Process.bound (run : Process σ T s g b u z Q t p)
    (ok : Balance σ T s g b u) : Account s g b z Q t p := by
  induction run with
  | done empty =>
    simp [Account,starts,ends,visits,cost,empty]
  | select _ _ ih =>
    obtain ⟨le,clean,first,details⟩ := ih ok
    refine ⟨le,clean,first,?_⟩
    simpa [Journey.start,Journey.finish,Journey.length,Journey.visits] using details
  | @send s g b u z Q t p clean _ live hit _ ih =>
    obtain ⟨le,simple,first,last,count,price⟩ := ih (ok.finish hit live)
    have gate := incoming ok live
    refine ⟨(Nat.succ_le_succ le).trans_eq (dec_sum gate),?_,?_,?_,?_,?_⟩
    · intro w hw
      rcases Multiset.mem_cons.mp hw with rfl|hw
      · exact clean
      exact simple w hw
    · intro v
      rw [starts_cons,first,add_comm,dec_eq hit]
    · intro v
      rw [ends_cons]
      have := last v
      have := dec_eq live v
      omega
    · intro v
      rw [visits_cons]
      have := count v
      have := dec_eq gate v
      omega
    rw [cost_cons]
    omega
  | @step s g b u z y r a Q t p l clean _ live fromEq edge edit _ ih =>
    obtain ⟨le,simple,first,last,count,price⟩ := ih (retreat ok live fromEq edge)
    obtain ⟨_,start,finish,volume,fewer⟩ := edit.bound clean fromEq
    have gate := incoming ok live
    refine ⟨(Nat.succ_le_succ le).trans_eq (dec_sum gate),simple,first,?_,?_,by omega⟩
    · intro v
      have line := last v
      rw [start,finish,move] at line
      have := dec_eq live v
      omega
    intro v
    have line := count v
    rw [start] at line
    have := dec_eq gate v
    have := fewer v
    omega

omit [Fintype G] in
theorem Simple.stack {w : Journey T σ} (h : Simple w) : Stack w w w.length := by
  induction w with
  | stop v => exact .stop v
  | @step a ha w ih =>
    have tail : Simple w := fun q => (Nat.le_add_left _ _).trans (h q)
    refine .push ha (ih tail) ?_
    have atHead := h (σ (w.start-a))
    simp [Journey.visits,Flow.Split.delta] at atHead
    exact atHead

omit [Fintype G] in
theorem simple_stacks (h : ∀ w ∈ Q, Simple w) : Stacks Q Q (cost Q) := by
  induction Q using Multiset.induction_on with
  | empty => exact .nil
  | cons w Q ih =>
    rw [cost_cons]
    exact .cons (h w (Multiset.mem_cons_self _ _)).stack (ih fun q hq =>
      h q (Multiset.mem_cons_of_mem hq))

variable {N : Data G} {j goal depth c : ℕ} {f : Arc G → ℕ}

def Streams (N : Data G) (f : Arc G → ℕ) (Q : Multiset (Journey N.D N.σ)) (t p : ℕ) :=
  Process N.σ N.D (fun v => f (feed v)) (fun v => f (gate v)) (fun v => f (drain v))
    (fun e => f (link e.1 e.2)) none Q t p

theorem Streams.bound {Q : Multiset (Journey N.D N.σ)}
    (run : Streams N f Q t p) (h : Sound N j f) :
    Output N f j Q ((∑ e, f e)+cost Q) ∧ cost Q+p ≤ t ∧ t ≤ j*N.C ∧
      t+p ≤ ∑ e, f e := by
  obtain ⟨le,simple,first,last,count,price⟩ :=
    Process.bound run (Long.balance h.valid)
  change t ≤ ∑ v, f (gate v) at le
  have size := le.trans h.gate_total
  have work : cost Q ≤ j*N.C := (Nat.le_add_right _ _).trans (price.trans size)
  refine ⟨⟨⟨Q,_,first,last,count,simple_stacks simple,rfl⟩,?_,?_,?_,?_,simple,work,?_⟩,
    price,size,?_⟩
  · rw [← start_sum,sum_congr rfl (fun q _ => first q),Long.total h.valid]
  · intro v
    rw [first]
    exact h.valid.bounded (feed v)
  · exact fun v => (last v).trans (h.valid.bounded (drain v))
  · exact fun v => (count v).trans (h.valid.bounded (gate v))
  · have units := Nat.le_mul_of_pos_right j N.cp
    linarith only [units,work,total_mass h]
  have eq := total_out h.valid (fun _ => 1)
  simp only [mul_one,← sum_mul,← Nat.cast_sum] at eq
  have volume : (∑ e, f e) = j+j+(∑ q, f (gate q))*(1+1) := by exact_mod_cast eq
  omega

/-- The online trace and the original budget hold for the same flow and paths. -/
theorem finish_online (fp : 0 < N.F) (trace : Run N goal 0 (fun _ => 0) j f depth c) :
    ∃ Q t p, Streams N f Q t p ∧ Done N goal j Q ∧ cost Q+p ≤ t ∧
      t ≤ j*N.C ∧ charge N c (t+p+cost Q) Q ≤ N.budget := by
  have ok := (trace.bound (zero _)).ok
  obtain ⟨Q,t,p,run⟩ := process (z:=none) (Long.balance ok.valid) trivial
  have path : Streams N f Q t p := run
  obtain ⟨out,price,steps,work⟩ := path.bound ok
  have charged := charged fp trace out
  refine ⟨Q,t,p,path,⟨⟨f,depth,c,_,trace,ok,out,trace.count (zero _),charged⟩,
    N.storage,out.size,out.first,out.last,out.count,out.simple,out.total⟩,price,steps,?_⟩
  unfold charge at charged ⊢
  omega

end ModularGame.Blocking.Streaming
