import ModularGame.Blocking.Cursor

/-!
# An online unit-path extraction trace

The state is either idle or holds one simple suffix with a live
exit at its start. Each preceding link is spent once, even when
the associated step closes a loop. A completed walk can be sent
to the output immediately. The multiset records only that output.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking.Streaming
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {σ : Equiv.Perm G} {T : Finset G}

inductive Process (σ : Equiv.Perm G) (T : Finset G) :
    (G → ℕ) → (G → ℕ) → (G → ℕ) → (G × G → ℕ) →
    Option (Journey T σ) → Multiset (Journey T σ) → ℕ → ℕ → Prop
  | done {s g b : G → ℕ} {u : G × G → ℕ} (empty : ∀ q, s q=0) :
      Process σ T s g b u none 0 0 0
  | select {s g b : G → ℕ} {u : G × G → ℕ} {q : G} {Q : Multiset (Journey T σ)}
      {t p : ℕ} (live : 0 < b q) (next : Process σ T s g b u (some (.stop q)) Q t p) :
      Process σ T s g b u none Q t p
  | send {s g b : G → ℕ} {u : G × G → ℕ} {z : Journey T σ}
      {Q : Multiset (Journey T σ)} {t p : ℕ}
      (clean : Simple z) (space : z.length ≤ Fintype.card G)
      (live : 0 < b z.start) (hit : 0 < s z.start)
      (next : Process σ T (dec s z.start) (dec g z.start) (dec b z.start) u none Q t p) :
      Process σ T s g b u (some z) (z ::ₘ Q) (t+1) p
  | step {s g b : G → ℕ} {u : G × G → ℕ} {z y : Journey T σ} {r a : G}
      {Q : Multiset (Journey T σ)} {t p l : ℕ}
      (clean : Simple z) (space : z.length ≤ Fintype.card G)
      (live : 0 < b z.start) (fromEq : σ.symm r+a=z.start)
      (edge : 0 < u (r,a)) (edit : Update z r a y l)
      (next : Process σ T s (dec g z.start) (move b z.start r) (dec u (r,a)) (some y) Q t p) :
      Process σ T s g b u (some z) Q (t+1) (p+l)

def Ready (b : G → ℕ) : Option (Journey T σ) → Prop
  | none => True
  | some z => Simple z ∧ 0 < b z.start

def priority : Option (Journey T σ) → ℕ
  | none => 1
  | some _ => 0

theorem process {s g b : G → ℕ} {u : G × G → ℕ} {z : Option (Journey T σ)}
    (ok : Balance σ T s g b u) (ready : Ready b z) :
    ∃ Q t p, Process σ T s g b u z Q t p := by
  cases z with
  | none =>
    by_cases idle : ∀ q, s q=0
    · exact ⟨_,_,_,.done idle⟩
    push Not at idle
    obtain ⟨q,hq⟩ := idle
    have bill : (∑ v, b v) ≠ 0 := by
      rw [heads ok]
      exact ((Nat.pos_of_ne_zero hq).trans_le
        (single_le_sum (f:=s) (fun _ _ => Nat.zero_le _) (mem_univ _))).ne'
    obtain ⟨r,_,positive⟩ := exists_ne_zero_of_sum_ne_zero bill
    have live := Nat.pos_of_ne_zero positive
    obtain ⟨Q,t,p,path⟩ := process (z:=some (.stop r)) ok ⟨stop_simple _,live⟩
    exact ⟨_,_,_,.select live path⟩
  | some z =>
    obtain ⟨clean,live⟩ := ready
    have decrease := Nat.lt_of_succ_le (dec_sum (incoming ok live)).le
    by_cases hit : 0 < s z.start
    · obtain ⟨Q,t,p,path⟩ := process (z:=none) (ok.finish hit live) trivial
      exact ⟨_,_,_,.send clean clean.space live hit path⟩
    obtain ⟨r,a,eq,edge⟩ := prev ok live hit
    obtain ⟨y,l,edit⟩ := update z r (ok.allowed _ edge)
    have info := edit.bound clean eq
    have active : 0<move b z.start r y.start := by simp [info.2.1,move,delta]
    obtain ⟨Q,t,p,path⟩ := process (z:=some y) (retreat ok live eq edge) ⟨info.1,active⟩
    exact ⟨_,_,_,.step clean clean.space live eq edge edit path⟩
termination_by (∑ v,g v,priority z)
decreasing_by
  all_goals
    subst_vars
    first | apply Prod.Lex.left; assumption | apply Prod.Lex.right; simp [priority]

end ModularGame.Blocking.Streaming
