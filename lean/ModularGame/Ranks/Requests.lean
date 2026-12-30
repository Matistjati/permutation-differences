import ModularGame.Ranks.Maintenance

/-!
# Generating a prefix query

Construct the digit cuts by a single descent in the ladder. A scan for
the next cut and a membership test at the left endpoint select the
required intervals. Thus there is no need to inspect any hole, label
list or pair count when generating the intervals for a fixed label and
a fixed threshold. A quadratic allowance in the ladder height per
request still gives a linear total per bisection.
-/
open Finset
noncomputable section
namespace ModularGame.Ranked
open Convolution Ranks

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] {h c : ℕ}

private theorem reverse_digit {d : ℕ} (s i : Fin d) : Ranks.flip s (Ranks.flip s i) = i := by
  apply Fin.ext
  have formula (j : Fin d) : (Ranks.flip s j).val =
      if j.val ≤ s.val then s.val-j.val else s.val+d-j.val := by
    unfold Ranks.flip
    split <;> simp [*]
  rw [formula,formula]
  split_ifs <;> omega

private theorem digit_range {d : ℕ} (s : Fin d) (q : ℕ) {j : ℕ}
    (hj : j ∈ digitCuts s q) : j ≤ 2*d := by
  simp only [digitCuts,mem_insert,mem_singleton] at hj
  omega

private theorem lifted_range {d : ℕ} (s i : Fin d) (q k : ℕ) {T : Finset ℕ}
    (small : ∀ t ∈ T, t ≤ 2*k) : ∀ t ∈ cuts s i q k T, t ≤ 2*(d*k) := by
  intro t ht
  rcases mem_union.mp ht with one|two
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp one
    have le : j ≤ 2*d := (mem_union.mp hj).elim (digit_range s q) (digit_range s (q+1))
    exact (Nat.mul_le_mul_left k le).trans_eq (by ring)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp two
  have := small j hj
  have up : k*(i.val+1) ≤ k*d := Nat.mul_le_mul_left _ i.isLt
  have down : k ≤ k*d := Nat.le_mul_of_pos_right _ (by have := i.isLt; omega)
  rw [Nat.mul_succ] at up
  rw [mul_comm d k]
  omega

/-- At each level, compute the unique digit containing the partial
row and recurse only in that digit. The remaining cuts are explicit
arithmetic expressions in the digit and the row size. -/
def digitPass (L : Ladder G h c) (v : G) (r : ℕ) :
    {T : Finset ℕ // T.card ≤ 6*h ∧ Constant L T (below L v r) ∧
      ∀ t ∈ T, t ≤ 2*Fintype.card G} := by
  induction L generalizing r with
  | @base G _ _ one =>
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp one.le
    exact ⟨∅,by simp,fun x y _ => by rw [Subsingleton.elim x y],by simp⟩
  | @more G K _ _ _ _ h c d L E ih =>
    by_cases large : Fintype.card G ≤ r
    · have full (x : G) : x ∈ below (L.more E) v r := ((L.more E).rank (v-x)).isLt.trans_le large
      exact ⟨∅,by simp,fun x y _ => iff_of_true (full x) (full y),by simp⟩
    let s := (E.table.symm v).1
    let z := (E.table.symm v).2
    have eq : E.table (s,z) = v := E.table.apply_symm_apply _
    have kp : 0 < Fintype.card K := Fintype.card_pos
    have qd : r/Fintype.card K < d :=
      (Nat.div_lt_iff_lt_mul kp).mpr (by rw [← E.card]; omega)
    let i := Ranks.flip s ⟨_,qd⟩
    have target : (Ranks.flip s i).val = r/Fintype.card K :=
      congrArg Fin.val (reverse_digit s ⟨_,qd⟩)
    let recursed := ih (center E s i z) (r%Fintype.card K)
    refine ⟨cuts s i (r/Fintype.card K) (Fintype.card K) recursed.val,
      (cuts_count _ _ _ _ _).trans (by have := recursed.property.1; omega),?_,?_⟩
    · have child := lift_prefix (Nat.mod_lt r kp) target recursed.property.2.1
      rw [eq,Nat.mod_add_div] at child
      exact child
    intro t ht
    have range := lifted_range s i (r/Fintype.card K) _ recursed.property.2.2 t ht
    rwa [E.card]

/-- One rank test at a candidate left endpoint suffices. -/
def startTest (L : Ladder G h c) (v : G) (r a : ℕ) : Bool :=
  if ha : a < Fintype.card G then decide ((L.rank (v-L.rank.symm ⟨a,ha⟩)).val < r)
  else false

theorem start_entry (L : Ladder G h c) (v : G) (r : ℕ) (x : G) :
    startTest L v r (L.rank x).val = true ↔ x ∈ below L v r := by
  simp [startTest, (L.rank x).isLt,below]

private theorem left_lt {a n : ℕ} (T : Finset ℕ) (ha : a < n) :
    a < close T n a := by
  have mem := min'_mem (insert n (T.filter (a < ·))) (insert_nonempty _ _)
  rcases mem_insert.mp mem with eq|lt
  · rw [close,eq]; exact ha
  exact (mem_filter.mp lt).2

/-- Read a request from the generated cuts by a bounded scan. -/
def generate (L : Ladder G h c) (v : G) (r : ℕ) : Query (Fintype.card G) := by
  let T := insert 0 (digitPass L v r).val
  refine ⟨T.filter (fun a => startTest L v r a),close T (Fintype.card G),?_⟩
  intro a ha
  have ok := (mem_filter.mp ha).2
  have lt : a < Fintype.card G := by
    by_contra ng
    simp [startTest,ng] at ok
  exact ⟨left_lt _ lt,close_le _ _ _⟩

theorem generate_describes (L : Ladder G h c) (v : G) (r : ℕ) :
    Query.Describes L (generate L v r) (below L v r) := by
  let T := (digitPass L v r).val
  have same : Constant L T (below L v r) := (digitPass L v r).property.2.1
  let A := insert 0 T
  let S := A.filter (fun a => startTest L v r a)
  have size : S.card ≤ 6*h+1 := (card_filter_le _ _).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right (digitPass L v r).property.1 _))
  refine ⟨size,?_,?_⟩
  · intro x
    have test (a : ℕ) (part : x ∈ interval L a (close A (Fintype.card G) a)) :
        x ∈ below L v r ↔ startTest L v r a = true := by
      let y := L.rank.symm ⟨a,part.1.trans_lt (L.rank x).isLt⟩
      have eq : (L.rank y).val = a := by simp [y]
      have here : a ≤ (L.rank y).val ∧ (L.rank y).val < close A (Fintype.card G) a := by
        rw [eq]
        exact ⟨le_rfl,part.1.trans_lt part.2⟩
      have hit := start_entry L v r y
      rw [eq] at hit
      exact (same x y (fixed part here)).trans hit.symm
    constructor
    · intro hx
      obtain ⟨a,ha,part⟩ := exists_part (L.rank x).isLt T
      exact ⟨a,mem_filter.mpr ⟨ha,(test a part).mp hx⟩,part⟩
    rintro ⟨a,ha,part⟩
    exact (test a part).mpr (mem_filter.mp ha).2
  intro a ha b hb ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (before_close (mem_filter.mp hb).1 lt hx.2).not_ge hy.1
  exact (before_close (mem_filter.mp ha).1 lt hy.2).not_ge hx.1


variable {L : Ladder G h c} {U : Set G} {q : Query (Fintype.card G)}

def Query.indices {n : ℕ} (p : Query n) :=
  p.starts.biUnion (fun a => Ico a (p.stop a))

private theorem index_mem {a j : ℕ} (ha : a ∈ q.starts) (hj : j ∈ Ico a (q.stop a)) :
    ∃ x, (L.rank x).val = j ∧ x ∈ interval L a (q.stop a) := by
  let y : Fin (Fintype.card G) := ⟨j,(mem_Ico.mp hj).2.trans_le (q.valid a ha).2⟩
  refine ⟨L.rank.symm y,?_,?_⟩
  · rw [L.rank.apply_symm_apply]
  simpa only [interval,Set.mem_ofPred,Equiv.apply_symm_apply,y] using mem_Ico.mp hj

theorem Query.Describes.member (e : Query.Describes L q U) (j : ℕ) :
    j ∈ q.indices ↔ ∃ x ∈ U, (L.rank x).val = j := by
  rw [Query.indices,mem_biUnion]
  constructor
  · rintro ⟨a,ha,hj⟩
    obtain ⟨x,eq,hit⟩ := index_mem (L:=L) (q:=q) ha hj
    exact ⟨x,(e.2.1 x).mpr ⟨a,ha,hit⟩,eq⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨a,ha,hit⟩ := (e.2.1 x).mp hx
  exact ⟨a,ha,mem_Ico.mpr hit⟩

theorem Query.Describes.total (e : Query.Describes L q U) (T : ℕ → ℕ) :
    q.read (partials T) = ∑ j ∈ q.indices, T j := by
  have dj : (↑q.starts : Set ℕ).PairwiseDisjoint (fun a => Ico a (q.stop a)) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro j hj hit
    obtain ⟨x,rfl,part⟩ := index_mem (L:=L) (q:=q) ha hj
    exact Set.disjoint_left.mp (e.2.2 a ha b hb ne) part (mem_Ico.mp hit)
  rw [Query.read,Query.indices,sum_biUnion dj]
  apply sum_congr rfl
  intro a ha
  rw [partials,partials,← sum_range_add_sum_Ico T (q.valid a ha).1.le]
  omega

/-- All prefix decompositions yield exactly the same numerical answer.
In particular the explicit digit pass can be used in the schedule. -/
theorem generate_eq (L : Ladder G h c) (v : G) (r : ℕ) (T : ℕ → ℕ) :
    (generate L v r).read (partials T) = (request L v r).read (partials T) := by
  have one := generate_describes L v r
  have two := describes L v r
  have he : (generate L v r).indices = (request L v r).indices := by
    ext j
    rw [one.member,two.member]
  rw [one.total,two.total,he]


theorem places (L : Ladder G h c) (R : Finset G) :
    R.image (place L R) = range R.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (place_lt L hx)
  rw [card_range,card_image_of_injOn (place_inj _ _)]

/-- On reading a cell member in rank order, append its rank plus one
to the cut table. The other thresholds are the two fixed endpoints. -/
theorem cut_table (L : Ladder G h c) (R : Finset G) (z : ℕ) :
    (z = 0 ∧ cut L R z = 0) ∨ (R.card < z ∧ cut L R z = Fintype.card G) ∨
      ∃ x ∈ R, z = place L R x + 1 ∧ cut L R z = (L.rank x).val+1 := by
  have rule (x : G) : z ≤ place L R x ↔ cut L R z ≤ (L.rank x).val :=
    (Classical.choose_spec (place_cut L R z)).2 x
  have zeroRank : ∃ x : G, (L.rank x).val = 0 := by
    refine ⟨L.rank.symm ⟨0,Fintype.card_pos⟩,?_⟩
    rw [L.rank.apply_symm_apply]
  by_cases zero : z = 0
  · obtain ⟨x,hx⟩ := zeroRank
    have := (rule x).mp (by omega)
    exact Or.inl ⟨zero,by omega⟩
  right
  have cap := cut_le L R z
  by_cases big : R.card < z
  · left
    refine ⟨big,?_⟩
    by_contra ne
    let y : G := L.rank.symm ⟨cut L R z,lt_of_le_of_ne cap ne⟩
    have eq : (L.rank y).val = cut L R z := by simp [y]
    have := (rule y).mpr eq.ge
    have lim : place L R y ≤ R.card := card_filter_le _ _
    omega
  right
  have mem : z-1 ∈ R.image (place L R) := by
    rw [places,mem_range]
    omega
  obtain ⟨x,hx,eq⟩ := mem_image.mp mem
  have lo : (L.rank x).val < cut L R z := lt_of_not_ge (mt (rule x).mpr (by omega))
  refine ⟨x,hx,by omega,?_⟩
  by_contra ne
  let y := L.rank.symm ⟨(L.rank x).val+1,by omega⟩
  have hy : (L.rank y).val = (L.rank x).val+1 := by simp [y]
  have lt := place_strict (L:=L) (y:=y) hx
    (show (L.rank x).val < (L.rank y).val by omega)
  have := (rule y).mp (by omega)
  omega

/-- For each digit allow a pass over up to 6h cuts and one row
operation. For each candidate start allow one membership test and
a scan over candidate ends. Charge both prefix entries of each
selected interval. -/
def toll (L : Ladder G h c) (v : G) (r : ℕ) :=
  let b := (insert 0 (digitPass L v r).val).card
  h*(6*h+1) + b*(b+1) + 2*(generate L v r).starts.card

theorem toll_le (L : Ladder G h c) (v : G) (r : ℕ) {q : ℕ}
    (qp : 0 < q) (hq : h ≤ q) :
    toll L v r ≤ 80*q^2 := by
  let b := (insert 0 (digitPass L v r).val).card
  have size : b ≤ 6*h+1 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (digitPass L v r).property.1 _)
  have small := (generate_describes L v r).1
  have top : q ≤ q*q := Nat.le_mul_of_pos_left _ qp
  calc
    _ ≤ q*(7*q) + (7*q)*(8*q) + 2*(7*q) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hq (by omega))
        (Nat.mul_le_mul (show b ≤ 7*q by omega) (by omega))) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := by nlinarith

theorem size_log_cube {n m q : ℕ} (pm : 0 < m) (width : 2^q ≤ 2*n) :
    blockSize n m * q^3 ≤ 512*n := by
  let r := (q+2)/3
  have sq : q^3 ≤ 108 * 2^r := by
    calc
      _ ≤ (3*r)^3 := Nat.pow_le_pow_left (by unfold r; omega) _
      _ = 27 * r^3 := by ring
      _ ≤ _ := by have := cube_le_exp r; omega
  have pow : (q^3)^3 ≤ 10077696*n := by
    calc
      _ ≤ (108*2^r)^3 := Nat.pow_le_pow_left sq _
      _ = 1259712 * 2^(r+r+r) := by rw [pow_add,pow_add]; ring
      _ ≤ 1259712 * 2^(q+2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold r; omega))
      _ ≤ _ := by rw [pow_add]; omega
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ (4*n^2)*(10077696*n) := Nat.mul_le_mul (size_cube pm) pow
    _ = 40310784 * n^3 := by ring
    _ ≤ 134217728 * n^3 := Nat.mul_le_mul_right _ (by decide)
    _ = (512*n)^3 := by ring


variable {I : Type*} {m k : ℕ} {x : I → G} {w : Window x m k}
  {R P : Finset G} {C : Finset I}

/-- Same bisection with explicitly generated requests. The second
coordinate allows for digit descent and scans of the cuts. -/
def generated (L : Ladder G h c) (R : Finset G) (x : I → G)
    (C : Finset I) (T : ℕ → ℕ) :=
  search (fun z => ∑ i ∈ C, (generate L (x i) (cut L R z)).read (partials T))
    (fun z => ∑ i ∈ C, toll L (x i) (cut L R z)) 0 (Nat.log 2 R.card+1)

theorem generated_first (L : Ladder G h c) (R : Finset G) (x : I → G)
    (C : Finset I) (T : ℕ → ℕ) :
    (generated L R x C T).1 = (locate L R x C T).1 := by
  simp only [generated,locate,search_first,generate_eq]
  rfl

theorem generated_work (L : Ladder G h c) (pm : 0 < m)
    (ck : C.card ≤ blockSize (Fintype.card G) m) (R : Finset G) (x : I → G) (T : ℕ → ℕ) :
    (generated L R x C T).2 ≤ 122880 * Fintype.card G := by
  let n := Fintype.card G
  let q := Nat.log 2 n + 1
  have pn : 0 < n := Fintype.card_pos
  have qp : 0 < q := Nat.succ_pos _
  have small : 2^q ≤ 2*n := by
    unfold q
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pn.ne')
  have high : n ≤ 2^q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hq : h ≤ q := L.height high
  have log : Nat.log 2 R.card + 1 ≤ q :=
    Nat.add_le_add_right (Nat.log_mono_right (card_le_univ R)) _
  have cost (z : ℕ) : (∑ i ∈ C, toll L (x i) (cut L R z)) ≤ C.card*(80*q^2) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => toll_le L _ _ qp hq
  calc
    _ ≤ 3*(C.card * (80*q^2)) * (Nat.log 2 R.card+1) := search_reads _ _ _ _ cost
    _ ≤ 3*(blockSize n m * (80*q^2))*q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ck)) log
    _ = 240*(blockSize n m * q^3) := by ring
    _ ≤ 240*(512*n) := Nat.mul_le_mul_left _ (size_log_cube pm small)
    _ = _ := by unfold n; ring

variable [DecidableEq G]

/-- Every batch of the ranked schedule can use these generated interval
requests with a linear allowance per bisection, including the scans
over all candidate interval endpoints. -/
theorem Planned.generated (p : Planned L w C P R)
    (pm : 0 < m) (hk : k = blockSize (Fintype.card G) m) (ck : C.card ≤ k) :
    (generated L R x C (table L P)).1 = w.target C P ∧
      (generated L R x C (table L P)).2 ≤ 122880*Fintype.card G :=
  ⟨(generated_first _ _ _ _ _).trans p.target,generated_work L pm (ck.trans hk.le) _ _ _⟩



/-- The arithmetic in the histogram search stays small. In particular
even the cumulative count over all surviving labels is at most 4n². -/
theorem Planned.count_bound (p : Planned L w C P R)
    (pm : 0 < m) (hk : k = blockSize (Fintype.card G) m)
    (ck : C.card ≤ k) (pk : P.card ≤ k) (z : ℕ) :
    (∑ i ∈ C, (generate L (x i) (cut L R z)).read (partials (table L P))) ≤
      4*(Fintype.card G)^2 := by
  simp only [generate_eq]
  change evaluate L R x C (partials (table L P)) z ≤ _
  rw [evaluate_eq L p.encloses,cumulative]
  refine (card_filter_le _ _).trans ?_
  rw [card_product,offDiag_card]
  have low : P.card * P.card - P.card ≤ k*k :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul pk pk)
  refine (Nat.mul_le_mul ck low).trans ?_
  rw [hk, ← mul_assoc, ← pow_two, ← pow_succ]
  exact size_cube pm

variable [DecidableEq I] {M N : Matching I G} {d b l u' : ℕ}

/-- The block allowance with generated requests. The term 122880n per
batch replaces the earlier charge for raw prefix reads. It covers the
digit descent, endpoint scans and reads together. -/
theorem Passes.generated_budget (p : Passes L R w M C P N d b l u')
    (ck : C.card ≤ k) (pk : P.card ≤ k) :
    ∃ f, Maintains L R w M C P (table L P) N d b l u' f ∧
      Fintype.card G + P.offDiag.card + b*(Fintype.card G + 122880*Fintype.card G) + f + l ≤
        122881 * charge (Fintype.card G) k w.levels d b l := by
  obtain ⟨f,mnt,work⟩ := p.maintained ck pk
  refine ⟨f,mnt,?_⟩
  have pairs : P.offDiag.card ≤ k^2 := by
    rw [offDiag_card,pow_two]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul pk pk)
  unfold charge
  rw [mul_add b,mul_left_comm b 122880,mul_add b,mul_add b,mul_add d,mul_one,mul_comm d k]
  rw [mul_assoc 3] at work
  omega

end ModularGame.Ranked
