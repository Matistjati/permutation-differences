import ModularGame.Lower.Fixed

/-!
# Locality of an exceptional insertion

For each occupied site we record the two holes reachable in each
direction through occupied sites. Two visits apart, a binary trace
moves by at most one unit. Only the two transitions touching the
exceptional displacement need introduce additional names.
-/
open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower.Binary

variable {I : Type*} [DecidableEq I] {n : ℕ} [NeZero n]
    {M : Matching I (ZMod n)} {x : I → ZMod n} {y : I → Bool} {e : I}
    {s p q h z : ZMod n} {L : List I}

open scoped Classical
def near (M : Matching I (ZMod n)) (p : ZMod n) :=
  (M.holes.filter fun s => Zone M s 1 p) ∪ (M.holes.filter fun s => Zone M s (-1) p)

omit [DecidableEq I] in
theorem near_iff : s ∈ near M p ↔ Zone M s 1 p ∨ Zone M s (-1) p := by
  classical
  simp only [near,mem_union,mem_filter,mem_holes]
  exact ⟨fun h => h.imp And.right And.right,fun h => h.imp
    (fun z => ⟨z.root,z⟩) (fun z => ⟨z.root,z⟩)⟩

omit [DecidableEq I] in
theorem near_size (M : Matching I (ZMod n)) (p : ZMod n) : (near M p).card ≤ 2 := by
  classical
  have one (b : ZMod n) : (M.holes.filter fun s => Zone M s b p).card ≤ 1 :=
    card_le_one.mpr (fun _ ha _ hb => (mem_filter.mp ha).2.unique (mem_filter.mp hb).2)
  exact (card_union_le _ _).trans (Nat.add_le_add (one _) (one _))

omit [DecidableEq I] in
theorem near_move (a : ¬ M.Free p) (b : ¬ M.Free q)
    (step : q = p ∨ q = p+1 ∨ q = p-1) : near M p ⊆ near M q := by
  intro u hu
  rw [near_iff] at hu ⊢
  rcases step with rfl|rfl|rfl
  · exact hu
  · exact hu.imp (fun g => g.next b) (fun g => by simpa using g.prev a)
  · exact hu.imp (fun g => g.prev a) (fun g => by rw [sub_eq_add_neg] at b ⊢; exact g.next b)

omit [DecidableEq I] [NeZero n] in
theorem trace_first {i : I} (tr : M.Trace x h s (i::L) z) :
    i ∈ M.used ∧ M.head x h i = s ∧ M.Trace x h (M.src i) L z := by
  cases tr with
  | step used tail => exact ⟨used,rfl,tail⟩

omit [DecidableEq I] in
theorem near_skip {i j k : I} (tr : M.Trace x h s (i::j::k::L) z)
    (model : Model x y e) (j0 : j ≠ e) (k0 : k ≠ e) :
    near M (M.src k) ⊆ near M (M.src i) := by
  obtain ⟨hi,_,tr'⟩ := trace_first tr
  obtain ⟨_,f,tr''⟩ := trace_first tr'
  obtain ⟨hk,g,_⟩ := trace_first tr''
  refine near_move (fun p => p k hk rfl) (fun p => p i hi rfl) ?_
  have eq : M.src i = M.src k + x k - x j := by
    rw [← f,head,dest,← g,head,dest]
    abel
  rw [eq,model k k0,model j j0]
  cases y k <;> cases y j <;> simp [bit]

def flag (i : I) (S : List I) := if i ∈ S then 2 else 0

/-- All source hits after the initial two introduce at most four further
nearby holes. The two flags count the possibly exceptional transitions. -/
theorem later_hits (model : Model x y e) (tr : M.Trace x h s L z) (distinct : L.Nodup) :
    ∃ B : Finset (ZMod n), B.card ≤ flag e L.tail + flag e L.tail.tail ∧
      ∀ i ∈ L, near M (M.src i) ⊆ B ∪ (L.take 2).toFinset.biUnion (fun j => near M (M.src j)) := by
  induction tr with
  | done =>
    exact ⟨∅,by simp,by simp⟩
  | @step i hi L _ tail ih =>
    match L with
    | [] =>
      exact ⟨∅,by simp,by simp⟩
    | [j] =>
      refine ⟨∅,by simp,?_⟩
      intro a ha u hu
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,by simpa using ha,hu⟩)
    | j::k::L =>
      have pair := (List.nodup_cons.mp distinct).2
      obtain ⟨B,hB,sub⟩ := ih pair
      let F := if j=e ∨ k=e then near M (M.src k) else ∅
      have count : (B ∪ F).card ≤ flag e (j::k::L) + flag e (k::L) := by
        apply (card_union_le _ _).trans
        simp only [List.tail_cons] at hB
        by_cases hit : j=e ∨ k=e
        · rw [show F = _ from ite_eq_left hit]
          have occ : flag e (j::k::L) = 2 := ite_eq_left
            (hit.elim (fun h => List.mem_cons.mpr (.inl h.symm))
              (fun h => List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl h.symm)))))
          have extra : flag e L = 0 := by
            refine ite_eq_right ?_
            intro he
            rcases hit with rfl|rfl
            · exact (List.nodup_cons.mp pair).1 (.tail _ he)
            · exact (List.nodup_cons.mp (List.nodup_cons.mp pair).2).1 he
          have size := near_size M (M.src k)
          rw [occ]
          omega
        · rw [show F = _ from ite_eq_right hit,card_empty]
          have le : flag e L ≤ flag e (j::k::L) := by
            simp only [flag,List.mem_cons]
            split <;> split <;> grind
          omega
      refine ⟨B ∪ F,count,?_⟩
      intro a ha u hu
      by_cases initial : a = i ∨ a = j
      · exact mem_union_right _ (mem_biUnion.mpr ⟨a,by simpa using initial,hu⟩)
      have rest := sub a (List.mem_cons.mp ha |>.resolve_left (not_or.mp initial).1) hu
      rcases mem_union.mp rest with h|h
      · exact mem_union_left _ (mem_union_left _ h)
      obtain ⟨v,hv,g⟩ := mem_biUnion.mp h
      simp only [List.take_succ_cons,List.take_zero,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with hj|hk <;> subst v
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,by simp,g⟩)
      · by_cases hit : j=e ∨ k=e
        · exact mem_union_left _ (mem_union_right _ (by simpa [F,hit] using g))
        · have step := near_skip (.step (i:=i) hi tail) model (not_or.mp hit).1 (not_or.mp hit).2
          exact mem_union_right _ (mem_biUnion.mpr ⟨i,by simp,step g⟩)


theorem damage (model : Model x y e) (ok : M.Valid x) (fs : M.Free s) (h : ZMod n) :
    ∃ B : Finset (ZMod n), B.card ≤ 8 ∧
      ∀ i ∈ M.path x h s, near M (M.src i) ⊆ B := by
  obtain ⟨L,u,tr⟩ := trace_exists ok fs h
  obtain ⟨B,hB,sub⟩ := later_hits model tr (tr.nodup ok fs)
  let A := (L.take 2).toFinset
  have two : A.card ≤ 2 := (List.toFinset_card_le _).trans (List.length_take_le _ _)
  let F (i : I) := near M (M.src i)
  have f : (A.biUnion F).card ≤ 4 := by
    refine card_biUnion_le.trans ?_
    have le := sum_le_card_nsmul A (fun i => (F i).card) 2 (fun i _ => near_size M (M.src i))
    rw [smul_eq_mul] at le
    omega
  have cap (S : List I) : flag e S ≤ 2 := by unfold flag; split <;> omega
  refine ⟨B ∪ A.biUnion F,(card_union_le _ _).trans (by have := cap L.tail; have := cap L.tail.tail; omega),?_⟩
  rw [← tr.toFinset_eq ok fs]
  exact fun i hi => sub i (List.mem_toFinset.mp hi)

def Open (M : Matching I (ZMod n)) (x : I → ZMod n) (p : ZMod n) :=
  ∀ i ∈ M.used, M.dest x i ≠ p

omit [NeZero n] [DecidableEq I] in
theorem Open.stop (op : Open M x p) (e : h-z=p) :
    ∀ j ∈ M.used, M.head x h j ≠ z := by
  intro j hj g
  apply op j hj
  rw [← e,← g,head,sub_sub_cancel]

omit [NeZero n] [DecidableEq I] in
theorem trace_open (tr : M.Trace x h s L z) : Open M x (h-z) := by
  intro j hj e
  exact tr.stop j hj (by rw [head,e,sub_sub_cancel])

variable {t u : ZMod n} {i : I}
omit [NeZero n] in
theorem Open.preserve (op : Open M x p) (tr : M.Trace x h s L z)
    (ok : M.Valid x) (eq : h=x i+s+t) (ne : h-z ≠ p) :
    Open (M.extend x h s t i) x p := by
  have away (u : ZMod n) (hit : M.Reaches x h s u) : h-u ≠ p := by
    intro e
    obtain ⟨_,walk⟩ := hit
    obtain ⟨_,same⟩ := walk.prepend (.done (op.stop e))
    exact ne (by rw [← (tr.unique ok same).2]; exact e)
  intro j hj
  by_cases ji : j=i
  · subst j
    intro e
    exact away s reaches_self (by rw [← e,dest,extend_src,eq]; abel)
  have active := (mem_insert.mp hj).resolve_left ji
  rw [dest,(extend_old ji).1]
  by_cases hit : M.Reaches x h s (M.src j)
  · rw [(flip_of_hit hit).1,head,dest]
    convert away (M.src j) hit using 2
    abel
  · rw [(flip_of_miss hit).1]
    exact op j active

omit [NeZero n] in
theorem Has.preserve (row : Has M x p q) (fresh : i ∉ M.used)
    (no : ¬ M.Reaches x h s p) (t : ZMod n) : Has (M.extend x h s t i) x p q := by
  obtain ⟨j,hj,rfl,rfl⟩ := row
  have ne : j ≠ i := fun e => fresh (e ▸ hj)
  exact ⟨j,mem_insert_of_mem hj,((extend_old ne).1.trans (flip_of_miss no).1),rfl⟩

end ModularGame.Lower.Binary
