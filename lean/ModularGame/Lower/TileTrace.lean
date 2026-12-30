import ModularGame.Lower.Tiles

/-!
# Exact traversal on two clean gaps

The even and odd vertices of the walk lie at consecutive offsets from
the two selected holes. A direct walk calculation identifies its endpoint
and length. The coverage lemma also certifies which old arcs may move.
-/
open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower.Binary

variable {I : Type*} {n : ℕ} {M : Matching I (ZMod n)} {x : I → ZMod n}
    {s t a b u h z : ZMod n} {i j k : ℕ} {g f : Gap}

def steps (g f : Gap) : ℕ := min g.r f.l
def reach (g f : Gap) : ℕ := min f.l (g.r+1)
def length (g f : Gap) : ℕ := min (2*f.l) (2*g.r+1)

theorem length_eq (g f : Gap) : length g f = steps g f + reach g f := by
  unfold length reach steps
  omega

theorem Has.arc (row : Has M x u a) (h : ZMod n) :
    ∃ i ∈ M.used, M.src i=u ∧ x i=a ∧ M.head x h i = h-u-a := by
  obtain ⟨i,hi,rfl,rfl⟩ := row
  exact ⟨i,hi,rfl,rfl,by rw [head,dest]; abel⟩

theorem backward (T : Tile M x a b t f) (j : ℕ) (lt : j < f.l) (s : ZMod n) :
    ∃ i ∈ M.used, M.src i=t+(j+1) • (-b) ∧ x i=a+b ∧
      M.head x (a+s+t) i = s+j • b := by
  obtain ⟨i,hi,src,lab,arc⟩ := (T.before (j+1) (by omega) lt).arc (a+s+t)
  refine ⟨i,hi,src,lab,?_⟩
  rw [arc,add_smul,one_smul,smul_neg]
  abel

theorem forward (S : Tile M x a b s g) (j : ℕ) (pos : 0 < j) (le : j ≤ g.r) (t : ZMod n) :
    ∃ i ∈ M.used, M.src i=s+j • b ∧ x i=a ∧
      M.head x (a+s+t) i = t+j • (-b) := by
  obtain ⟨i,hi,src,lab,arc⟩ := (S.rest j pos le).arc (a+s+t)
  refine ⟨i,hi,src,lab,?_⟩
  rw [arc,smul_neg]
  abel

variable (S : Tile M x a b s g) (T : Tile M x a b t f)
include S T

theorem even_walk {j : ℕ} (le : j ≤ steps g f) :
    M.Walk x (a+s+t) s (s+j • b) (2*j) := by
  unfold steps at le
  induction j with
  | zero => simp only [zero_smul,add_zero,mul_zero]; exact .stop
  | succ j ih =>
    obtain ⟨i,hi,e,_,arc⟩ := backward T j (by omega) s
    obtain ⟨k,hk,r,_,arc'⟩ := forward S (j+1) (by omega) (by omega) t
    rw [← r,Nat.mul_succ]
    refine .step hk ?_
    rw [arc',← e]
    refine .step hi ?_
    rw [arc]
    exact ih (by omega)

theorem odd_walk {j : ℕ} (pos : 0 < j) (le : j ≤ reach g f) :
    M.Walk x (a+s+t) s (t+j • (-b)) (2*j-1) := by
  obtain _|j := j
  · omega
  unfold reach at le
  obtain ⟨i,hi,e,_,arc⟩ := backward T j (by omega) s
  rw [← e,show 2*(j+1)-1=2*j+1 by omega]
  refine .step hi ?_
  rw [arc]
  exact even_walk S T (by unfold steps; omega)

omit S T in
theorem walk_end {u : ZMod n} (w : M.Walk x h s u j) (stop : Open M x (h-u)) :
    ∃ L, M.Trace x h s L u := w.prepend (.done (stop.stop rfl))

omit S in
theorem end_left (s : ZMod n) : Open M x (a+s+t-(s+f.l • b)) := by
  convert T.left using 1
  unfold Gap.left
  abel

omit T in
theorem end_right (t : ZMod n) : Open M x (a+s+t-(t+(g.r+1) • (-b))) := by
  convert S.right using 1
  rw [Gap.right,smul_neg]
  abel

omit S T in
/-- In a terminating walk the length is independent of its construction. -/
theorem walk_toll [NeZero n] (ok : M.Valid x) (fs : M.Free s)
    (w : M.Walk x h s u j) (stop : Open M x (h-u)) :
    (M.path x h s).card = j := by
  obtain ⟨V,tr⟩ := walk_end w stop
  have depth := tr.depth (Walk.stop (M:=M) (x:=x) (h:=h) (s:=s))
  rw [zero_add,tr.length_eq ok fs] at depth
  exact (depth.unique ok fs fs w).2

theorem first_eq [NeZero n] (ok : M.Valid x) :
    first M x a (s,t) = length g f := by
  change (M.path x (a+s+t) s).card = _
  unfold length
  by_cases le : f.l ≤ g.r
  · rw [min_eq_left (by omega)]
    exact walk_toll ok S.hole (even_walk S T (le_min le le_rfl)) (end_left T s)
  · rw [min_eq_right (by omega),show 2*g.r+1=2*(g.r+1)-1 by omega]
    exact walk_toll ok S.hole (odd_walk S T (by omega) (le_min (by omega) le_rfl)) (end_right S t)

def scope (s t b : ZMod n) (g f : Gap) (u : ZMod n) : Prop :=
  (∃ j : ℕ, j ≤ steps g f ∧ u=s+j • b) ∨
  (∃ j : ℕ, 0 < j ∧ j ≤ reach g f ∧ u=t+j • (-b))

theorem covers (ok : M.Valid x) (hit : M.Reaches x (a+s+t) s u) : scope s t b g f u := by
  obtain ⟨_,w⟩ := hit
  induction w with
  | stop => exact .inl ⟨0,Nat.zero_le _,by simp⟩
  | @step i hi _ _ ih =>
    rcases ih with ⟨j,le,at_s⟩ | ⟨j,pos,le,at_t⟩
    · unfold steps at le
      by_cases last : j=f.l
      · subst j
        exact ((end_left T s).stop rfl i hi at_s).elim
      obtain ⟨k,hk,e,_,arc⟩ := backward T j (by omega) s
      have eq := ok.head_inj (a+s+t) hi hk (at_s.trans arc.symm)
      exact .inr ⟨j+1,by omega,by unfold reach; omega,eq ▸ e⟩
    · unfold reach at le
      by_cases last : j=g.r+1
      · subst j
        exact ((end_right S t).stop rfl i hi at_t).elim
      obtain ⟨k,hk,e,_,arc⟩ := forward S j pos (by omega) t
      have eq := ok.head_inj (a+s+t) hi hk (at_t.trans arc.symm)
      exact .inl ⟨j,by unfold steps; omega,eq ▸ e⟩

end ModularGame.Lower.Binary
