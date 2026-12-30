import ModularGame.Random

/-!
# A fixed input incurring exactly binomial(n-1,2) arc traversals

Keep the returned hole as the distinguished one and use the fresh
holes 1,2,... in that order. On this input the distinguished hole
after k insertions is the residue of max(k-1,0). Thus the input can
be written down before any execution. The proof follows actual
predecessor traces and every execution of this particular rule.
-/
open Finset
noncomputable section
namespace ModularGame.Fixed
open Matching

section Reversal

variable {I G : Type*} [AddCommGroup G] {M N : Matching I G}
  {x : I → G} {h s u v t : G} {i : I} {L B : List I}

theorem reversed (look : M.Trace x h v L u)
    (turn : ∀ j ∈ M.used, j ∈ N.used ∧ N.src j=M.head x h j ∧ N.head x h j=M.src j)
    (base : N.Trace x h v B t) : N.Trace x h u (L.reverse ++ B) t := by
  induction look generalizing B with
  | done => exact base
  | @step j hj L u _ ih =>
    obtain ⟨hit,src,head⟩ := turn j hj
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    rw [← head]
    exact .step hit (src.symm ▸ base)

variable [DecidableEq I]

theorem lengthen (ok : M.Valid x) (fresh : i ∉ M.used) (hs : M.Free s)
    (ht : M.Free t) (ne : s ≠ t) (shift : h=x i+s+t)
    (look : M.Trace x h s L u) (all : L.length=M.used.card) :
    (M.extend x h s t i).Trace x h u (L.reverse ++ [i]) t := by
  let A := M.extend x h s t i
  have every : M.path x h s=M.used :=
    eq_of_subset_of_card_le path_subset (by rw [← look.length_eq ok hs,all])
  have turn (j : I) (hj : j ∈ M.used) :
      j ∈ A.used ∧ A.src j=M.head x h j ∧ A.head x h j=M.src j := by
    have old := extend_old (x:=x) (M:=M) (s:=s) (h:=h) (t:=t) (show j≠i by
      rintro rfl; contradiction)
    have hit := flip_of_hit (mem_path.mp (show j ∈ M.path x h s by rw [every]; exact hj)).2
    exact ⟨mem_insert_of_mem hj,old.1.trans hit.1,old.2.trans hit.2⟩
  have stop (j : I) (hj : j ∈ A.used) : A.head x h j ≠ t := by
    rcases mem_insert.mp hj with rfl|old
    · exact (extend_head (M:=M) shift).trans_ne ne
    rw [(turn j old).2.2]
    exact ht j old
  apply reversed look turn
  have hi : i ∈ A.used := mem_insert_self _ _
  have entry : A.head x h i=s := extend_head shift
  have src : A.src i=t := extend_src
  have tail : A.Trace x h (A.src i) [] t := by rw [src]; exact .done stop
  exact entry ▸ Trace.step hi tail

end Reversal

abbrev Board (n : ℕ) := Matching (Fin n) (ZMod n)

def distinguished (n k : ℕ) : ZMod n := (↑(k-1:ℕ):ZMod n)
def freshHole (n k : ℕ) : ZMod n := (↑(k+1:ℕ):ZMod n)

def letter {n : ℕ} (i : Fin n) : ZMod n :=
  -distinguished n i.val - freshHole n i.val

def last (n : ℕ) [NeZero n] : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩

def input (n : ℕ) [NeZero n] : Fin n → ZMod n :=
  Function.update letter (last n) (-(∑ i ∈ univ.erase (last n), letter i))

variable {n : ℕ} [NeZero n] {k c : ℕ} {M : Board n} {s : ZMod n} {i : Fin n}

theorem balanced (n : ℕ) [NeZero n] : ∑ i, input n i = 0 := by
  rw [← sum_erase_add _ _ (mem_univ (last n))]
  have e : (∑ i ∈ univ.erase (last n), input n i) =
      ∑ i ∈ univ.erase (last n), letter i :=
    sum_congr rfl fun _ hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
  rw [e,input,Function.update_self,add_neg_cancel]

theorem shift_zero (small : k+1<n) (index : i.val=k) (hole : s=distinguished n k) :
    input n i + s + freshHole n k = 0 := by
  have ne : i≠last n := by
    intro eq
    have e : i.val=n-1 := congrArg Fin.val eq
    omega
  rw [input,Function.update_of_ne ne,letter,index,hole]
  abel

omit [NeZero n] in
theorem distinct {a b : ℕ} (ab : a < b) (bn : b < n) :
    (a:ZMod n) ≠ (b:ZMod n) := by
  intro eq
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (ab.trans bn),ZMod.val_natCast_of_lt bn] at h
  exact ab.ne h

/-- The rule does not inspect future input values. Cost is incremented
by the actual trace length and the next distinguished hole is the
one returned by that trace. -/
inductive Rule (x : Fin n → ZMod n) : ℕ → Board n → ZMod n → ℕ → Prop
  | start : Rule x 0 (Matching.empty _ _) 0 0
  | step {k c : ℕ} {M : Board n} {s u : ZMod n} {i : Fin n} {L : List (Fin n)}
      (past : Rule x k M s c) (small : k+1<n) (index : i.val=k) (fresh : i∉M.used)
      (hs : M.Free s) (ht : M.Free (freshHole n k)) (ne : s ≠ freshHole n k)
      (look : M.Trace x (x i+s+freshHole n k) s L u) :
      Rule x (k+1) (M.draw x i (s,freshHole n k)) u (c+L.length)

omit [NeZero n] in
theorem Rule.exec {x : Fin n → ZMod n} (run : Rule x k M s c) :
    Exec x (Matching.empty _ _) M c := by
  induction run with
  | start => exact .nil _
  | step _ _ _ fresh hs ht ne look ih =>
    exact ih.trans (by
      have step := Exec.step fresh hs ht ne rfl look (Exec.nil _)
      rw [add_zero] at step
      exact step)

structure State (k : ℕ) (M : Board n) (s : ZMod n) (c : ℕ) : Prop where
  valid : M.Valid (input n)
  used : ∀ i, i ∈ M.used ↔ i.val < k
  card : M.used.card=k
  hole : s=distinguished n k
  free : M.Free s
  future : ∀ j : ℕ, k<j → j<n → M.Free (j:ZMod n)
  path : ∃ L, M.Trace (input n) 0 s L (k:ZMod n) ∧ L.length=k
  charge : 2*c=k*(k-1)

theorem initial (n : ℕ) [NeZero n] :
    State 0 (Matching.empty _ _) (0:ZMod n) 0 := by
  refine ⟨empty_valid _,by simp [Matching.empty],rfl,by simp [distinguished],
    by simp [Matching.Free,Matching.empty],by simp [Matching.Free,Matching.empty],
    ⟨[],?_,rfl⟩,rfl⟩
  rw [Nat.cast_zero]
  exact .done (by simp [Matching.empty])

theorem State.next (h : State k M s c) (small : k+1<n) (index : i.val=k)
    (fresh : i∉M.used) (ht : M.Free (freshHole n k)) (ne : s≠freshHole n k)
    {L : List (Fin n)} {u : ZMod n}
    (look : M.Trace (input n) (input n i+s+freshHole n k) s L u) :
    State (k+1) (M.draw (input n) i (s,freshHole n k)) u (c+L.length) := by
  have shift := shift_zero small index h.hole
  rw [shift] at look
  obtain ⟨B,old,len⟩ := h.path
  obtain ⟨rfl,rfl⟩ := old.unique h.valid look
  let t := freshHole n k
  let A := M.extend (input n) 0 s t i
  have drawn : M.draw (input n) i (s,t) = A := by
    change M.extend _ (input n i+s+freshHole n k) _ _ _ = _
    rw [shift]
  rw [drawn]
  refine ⟨extend_valid h.valid h.free ht ne fresh shift.symm,?_,?_,?_,
    look.return_free ht ne i,?_,?_,?_⟩
  · intro j
    rw [show A.used=insert i M.used from rfl,mem_insert,h.used,Fin.ext_iff,index]
    omega
  · rw [show A.used=insert i M.used from rfl,card_insert_of_notMem fresh,h.card]
  · simp [distinguished]
  · intro j kj jn
    have low : s ≠ (j:ZMod n) := by
      rw [h.hole,distinguished]
      exact distinct (by omega) jn
    exact extend_free h.valid h.free (h.future j (by omega) jn)
      low.symm (distinct kj jn).symm
  · exact ⟨_,lengthen h.valid fresh h.free ht ne shift.symm look (len.trans h.card.symm),
      by simp [len]⟩
  have eq := h.charge
  rw [len]
  cases k with
  | zero => simp at eq ⊢; omega
  | succ k =>
    rw [Nat.succ_sub_one] at eq ⊢
    linarith

theorem Rule.state (run : Rule (input n) k M s c) : State k M s c := by
  induction run with
  | start => exact initial _
  | step _ small index fresh _ ht ne look ih => exact ih.next small index fresh ht ne look

theorem exists_rule (le : k<n) : ∃ M s c, Rule (input n) k M s c := by
  induction k with
  | zero => exact ⟨_,_,_,.start⟩
  | succ k ih =>
    obtain ⟨M,s,c,run⟩ := ih (by omega)
    have h := run.state
    let i : Fin n := ⟨k,by omega⟩
    have hi : i ∉ M.used := (h.used i).not.mpr (lt_irrefl k)
    have ne : s≠freshHole n k := by
      rw [h.hole,distinguished,freshHole]
      exact distinct (by omega) le
    obtain ⟨L,u,look⟩ := trace_exists h.valid h.free (input n i+s+freshHole n k)
    exact ⟨_,_,_,.step run le rfl hi h.free (h.future _ (by omega) le) ne look⟩

theorem Rule.cost (run : Rule (input n) k M s c) :
    c=k*(k-1)/2 := by have := run.state.charge; omega

theorem Rule.complete (run : Rule (input n) (n-1) M s c) :
    ∃ a b : Fin n ≃ ZMod n, (∀ i, b i - a i = input n i) ∧
      ∀ i ∈ M.used, a i=M.src i ∧ b i=M.dest (input n) i := by
  have one : M.pending = {last n} := by
    ext i
    rw [mem_pending,run.state.used,mem_singleton,Fin.ext_iff]
    change ¬i.val<n-1 ↔ i.val=n-1
    omega
  exact run.state.valid.finish (by rw [Fintype.card_fin,ZMod.card]) one (balanced _)

/-- The lower bound is for this fixed distinguished-hole rule. -/
theorem quadratic (n : ℕ) [NeZero n] :
    ∑ i, input n i = 0 ∧
    (∃ M s, Rule (input n) (n-1) M s ((n-1)*(n-2)/2)) ∧
    ∀ M s c, Rule (input n) (n-1) M s c →
      c=(n-1)*(n-2)/2 ∧ Exec (input n) (Matching.empty _ _) M c ∧
      ∃ a b : Fin n ≃ ZMod n, (∀ i, b i-a i=input n i) ∧
        ∀ i ∈ M.used, a i=M.src i ∧ b i=M.dest (input n) i := by
  have eq : n-1-1=n-2 := by omega
  refine ⟨balanced n,?_,?_⟩
  · obtain ⟨M,s,c,run⟩ := exists_rule (n:=n) (k:=n-1) (by have := NeZero.pos n; omega)
    rw [← eq,← run.cost]
    exact ⟨M,s,run⟩
  intro M s c run
  exact ⟨by rw [run.cost,eq],run.exec,run.complete⟩

end ModularGame.Fixed
