import ModularGame.Lower.TileTrace

/-!
# The two records after a binary reflection

The surviving gap moves its vacancy by a prescribed number of steps.
All sources of the departing gap have the same displacement. Its left
boundary in this orientation is the unique destination newly consumed.
-/
open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower.Binary
variable {I : Type*} [DecidableEq I] {n : ℕ} [NeZero n] {M N : Matching I (ZMod n)}
    {x : I → ZMod n} {s t a b p u v h : ZMod n} {i : I} {j : ℕ} {g f r : Gap}

def moved (M : Matching I (ZMod n)) (x : I → ZMod n) (i : I) (a s t : ZMod n) :=
  M.extend x (a+s+t) s t i

/-- Summary in the view where the departing gap merges to its left. -/
structure Edit (M N : Matching I (ZMod n)) (x : I → ZMod n)
    (a b s t : ZMod n) (g f : Gap) (j : ℕ) : Prop where
  survive : Inside N x a b (s+j • b) (g.shift j)
  filled : Block N x a b (f.left a b t) f.w
  keep : ∀ p r, Tile M x a b p r → p ≠ s → p ≠ t → Inside N x a b p r
  spare : ∀ d, Open M x d → f.left a b t ≠ d → Open N x d

variable (S : Tile M x a b s g) (T : Tile M x a b t f)
    (ok : M.Valid x) (fresh : i ∉ M.used) (ne : b ≠ 0) (st : s ≠ t)

include S T ok
omit [DecidableEq I] [NeZero n] in
theorem swept (old : Has M x u v) (hit : M.Reaches x (a+s+t) s u) :
    (v=a ∧ ∃ j : ℕ, 0<j ∧ j ≤ steps g f ∧ u=s+j • b) ∨
    (v=a+b ∧ ∃ j : ℕ, 0<j ∧ j ≤ reach g f ∧ u=t+j • (-b)) := by
  rcases covers S T ok hit with ⟨j,le,rfl⟩|⟨j,pos,le,rfl⟩
  · have pos : 0 < j := by
      by_contra! h
      rw [show j=0 by omega,zero_smul,add_zero] at old
      exact old.busy S.hole
    exact .inl ⟨old.unique ok (S.rest _ pos (le_trans le (min_le_left _ _))),j,pos,le,rfl⟩
  · exact .inr ⟨old.unique ok (T.before _ pos (le_trans le (min_le_left _ _))),j,pos,le,rfl⟩

include fresh ne
omit [NeZero n] in
theorem keep_right (R : Tile M x a b p r) (pos : 0 < j) (le : j ≤ r.r)
    (safe : p=s → steps g f < j) : Has (moved M x i a s t) x (p+j • b) a := by
  have row := R.rest j pos le
  refine row.preserve fresh ?_ t
  intro hit
  rcases swept S T ok row hit with ⟨_,k,_,kl,e⟩ | ⟨bad,_⟩
  · have sp : p=s := (R.rest.zone R.hole le).unique
      (e.symm ▸ S.rest.zone S.hole (kl.trans (min_le_left _ _)))
    have lt := safe sp
    subst p
    exact R.rest.separate R.hole (by exact kl.trans_lt lt) le e.symm
  · exact ne (by simpa using bad.symm)

omit [NeZero n] in
theorem keep_left (R : Tile M x a b p r) (pos : 0 < j) (le : j ≤ r.l)
    (safe : p=t → reach g f < j) : Has (moved M x i a s t) x (p+j • (-b)) (a+b) := by
  have row := R.before j pos le
  refine row.preserve fresh ?_ t
  intro hit
  rcases swept S T ok row hit with ⟨bad,_⟩ | ⟨_,k,_,kl,e⟩
  · exact ne (by simpa using bad)
  · have sp : p=t := (R.before.zone R.hole le).unique
      (e.symm ▸ T.before.zone T.hole (kl.trans (min_le_left _ _)))
    have lt := safe sp
    subst p
    exact R.before.separate R.hole (by exact kl.trans_lt lt) le e.symm

omit [NeZero n] in
theorem keep_other (R : Tile M x a b p r) (ps : p ≠ s) (pt : p ≠ t) :
    Inside (moved M x i a s t) x a b p r := by
  refine ⟨extend_free ok S.hole R.hole ps pt,?_,?_⟩
  · exact fun _ h e => keep_left S T ok fresh ne R h e (fun f => (pt f).elim)
  · exact fun _ h e => keep_right S T ok fresh ne R h e (fun f => (ps f).elim)

omit ok ne [NeZero n] in
theorem replace_s : Replaced (moved M x i a s t) x a b s (reach g f) := by
  intro j hj
  unfold reach at hj
  obtain ⟨k,hk,src,lab,arc⟩ := backward T j (by omega) s
  have hit : M.Reaches x (a+s+t) s (M.src k) := by
    refine ⟨2*j+1,.step hk ?_⟩
    rw [arc]
    exact even_walk S T (by unfold steps; omega)
  have ki : k ≠ i := fun e => fresh (e ▸ hk)
  exact ⟨k,mem_insert_of_mem hk,(extend_old ki).1.trans ((flip_of_hit hit).1.trans arc),lab⟩

omit ok ne [NeZero n] in
theorem replace_t (xi : x i = a) :
    Replaced (moved M x i a s t) x (a+b) (-b) t (steps g f + 1) := by
  intro j hj
  unfold steps at hj
  rw [add_neg_cancel_right]
  by_cases z : j=0
  · rw [z,zero_smul,add_zero]
    exact ⟨i,mem_insert_self _ _,extend_src,xi⟩
  · obtain ⟨k,hk,src,lab,arc⟩ := forward S j (by omega) (by omega) t
    have hit : M.Reaches x (a+s+t) s (M.src k) := by
      rw [src]; exact ⟨_,even_walk S T (by unfold steps; omega)⟩
    have ki : k ≠ i := fun e => fresh (e ▸ hk)
    exact ⟨k,mem_insert_of_mem hk,(extend_old ki).1.trans ((flip_of_hit hit).1.trans arc),lab⟩


omit S T ok fresh ne [NeZero n] [DecidableEq I] in
theorem Inside.rev (h : Inside N x a b p g) : Inside N x (a+b) (-b) p g.rev :=
  ⟨h.hole,by simpa [Gap.rev] using h.rest,h.before⟩

include st
omit [NeZero n] in
theorem edit_left (xi : x i = a) (le : f.l ≤ g.r) :
    Edit M (moved M x i a s t) x a b s t g f f.l := by
  obtain ⟨L,tr⟩ := walk_end (even_walk S T (le_min le le_rfl)) (end_left T s)
  have ss : steps g f = f.l := min_eq_right le
  have rr : reach g f = f.l := min_eq_left (by omega)
  refine ⟨survivor le (tr.return_free T.hole st i) ?_ ?_ ?_,fill ?_ ?_,?_,?_⟩
  · exact fun _ h e => keep_left S T ok fresh ne S h e (fun f => (st f).elim)
  · exact fun _ h e => keep_right S T ok fresh ne S (by omega) e (fun _ => by rwa [ss])
  · rw [← rr]; exact replace_s S T fresh
  · exact fun _ h e => keep_right S T ok fresh ne T h e (fun f => (st f.symm).elim)
  · rw [← ss]
    exact replace_t S T fresh xi
  · exact fun _ _ h ps pt => keep_other S T ok fresh ne h ps pt
  · intro d op dn
    refine op.preserve tr ok (by rw [xi]) ?_
    convert dn using 2
    unfold Gap.left
    abel

omit [NeZero n] in
theorem edit_right (xi : x i = a) (lt : g.r < f.l) :
    Edit M (moved M x i a s t) x (a+b) (-b) t s f.rev g.rev (g.r+1) := by
  obtain ⟨L,tr⟩ := walk_end (odd_walk S T (by omega) (le_min lt le_rfl)) (end_right S t)
  have ss : steps g f = g.r := min_eq_left lt.le
  have rr : reach g f = g.r+1 := min_eq_right lt
  refine ⟨survivor lt (tr.return_free T.hole st i) ?_ ?_ ?_,fill ?_ ?_,?_,?_⟩
  · simp only [add_neg_cancel_right,neg_neg,Gap.rev]
    exact fun _ h e => keep_right S T ok fresh ne T h e (fun f => (st f.symm).elim)
  · exact fun _ h e => keep_left S T ok fresh ne T (by omega) e (fun _ => by rwa [rr])
  · rw [← ss]
    exact replace_t S T fresh xi
  · exact fun _ h e => keep_left S T ok fresh ne S h e (fun f => (st f).elim)
  · simp only [add_neg_cancel_right,neg_neg,Gap.rev]
    rw [← rr]
    exact replace_s S T fresh
  · intro p r h pt ps
    have q : Tile M x a b p r.rev := (tile_rev (g:=r.rev)).mp h
    exact (keep_other S T ok fresh ne q ps pt).rev
  · intro d op dn
    refine op.preserve tr ok (by rw [xi]) ?_
    rw [Gap.left_rev] at dn
    convert dn using 2
    rw [Gap.right,smul_neg]
    abel

end ModularGame.Lower.Binary
