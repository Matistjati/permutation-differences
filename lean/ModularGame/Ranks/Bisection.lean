import ModularGame.Ranks.Window
import ModularGame.Ranks.Position
import ModularGame.Schedule

/-!
# Bisection in a finite abelian group

Order the sum cell by its positions in a single ladder. The preimage of
a local prefix, restricted to sums in that cell, is a prefix of the full
rank order. A table indexed by the ranks of **negated** pair sums turns
the shift by a label into a reflection, so the existing digit cuts give
the prefix queries directly.

The ordered off-diagonal convention of `Rounds` doubles every count
relative to counting unordered pairs and leaves all comparisons unchanged.
-/
open Finset
noncomputable section
namespace ModularGame.Ranked
open Convolution Ranks

variable {I G : Type*} [AddCommGroup G] [Fintype G] {h c : ℕ}
  (L : Ladder G h c)

/-- Key of one ordered pair in the histogram. -/
def key (p : G × G) : ℕ := (L.rank (-(p.1+p.2))).val

/-- Count by rank, using only the two holes in each pair. -/
def table (P : Finset G) (r : ℕ) :=
  (P.offDiag.filter (fun p => key L p = r)).card

def partials (T : ℕ → ℕ) (z : ℕ) := ∑ r ∈ range z, T r

theorem partials_eq (P : Finset G) (z : ℕ) :
    partials (table L P) z = cumulative P.offDiag (key L) z := by
  induction z with
  | zero => simp [partials, cumulative]
  | succ z ih =>
    have le : cumulative P.offDiag (key L) z ≤ cumulative P.offDiag (key L) (z+1) :=
      card_le_card (fun p hp => mem_filter.mpr
        ⟨(mem_filter.mp hp).1, Nat.lt_succ_of_lt (mem_filter.mp hp).2⟩)
    rw [partials, sum_range_succ, ← partials, ih, table, ← successive]
    omega

private theorem difference (P : Finset G) {a b : ℕ} (le : a ≤ b) :
    partials (table L P) b - partials (table L P) a =
      (P.offDiag.filter (fun p => a ≤ key L p ∧ key L p < b)).card := by
  rw [partials_eq, partials_eq]
  have eq := card_filter_add_card_filter_not (s := P.offDiag.filter (fun p => key L p < b))
    (fun p => key L p < a)
  have both : (fun p => key L p < b ∧ key L p < a) = (fun p => key L p < a) := by
    funext p
    apply propext
    omega
  have within : (fun p => key L p < b ∧ ¬key L p < a) =
      (fun p => a ≤ key L p ∧ key L p < b) := by
    funext p
    apply propext
    omega
  simp only [filter_filter,both,within] at eq
  unfold cumulative
  omega

/-- A request is a list of rank intervals. Each interval uses just two
entries of the shared prefix table, with both subscripts in [0,n]. -/
structure Query (n : ℕ) where
  starts : Finset ℕ
  stop : ℕ → ℕ
  valid : ∀ a ∈ starts, a < stop a ∧ stop a ≤ n

def Query.read {n : ℕ} (q : Query n) (F : ℕ → ℕ) :=
  ∑ a ∈ q.starts, (F (q.stop a) - F a)

def Query.Describes (q : Query (Fintype.card G)) (U : Set G) : Prop :=
  q.starts.card ≤ 6*h+1 ∧
  (∀ v, v ∈ U ↔ ∃ a ∈ q.starts, v ∈ interval L a (q.stop a)) ∧
  (∀ a ∈ q.starts, ∀ b ∈ q.starts, a ≠ b →
    Disjoint (interval L a (q.stop a)) (interval L b (q.stop b)))

/-- The cuts depend on the ladder, label and threshold only. In particular
the hole list and its histogram play no part in constructing them. -/
theorem requests (v : G) (r : ℕ) :
    ∃ q, Query.Describes L q (below L v r) := by
  obtain ⟨T,ts,fixed⟩ := prefix_cuts L v r
  obtain ⟨R,b,sz,valid,rule,dj⟩ := fixed.pieces
  exact ⟨⟨R,b,valid⟩,sz.trans (by omega),rule,dj⟩

def request (v : G) (r : ℕ) := Classical.choose (requests L v r)

theorem describes (v : G) (r : ℕ) :
    Query.Describes L (request L v r) (below L v r) :=
  Classical.choose_spec (requests L v r)

variable [DecidableEq G]

/-- A reflected prefix is evaluated by additions and subtractions of
prefixes of the pair histogram. No triple enumeration is used. -/
theorem request_eq (v : G) (r : ℕ) (P : Finset G) :
    (request L v r).read (partials (table L P)) =
      (P.offDiag.filter (fun p => (L.rank (v+p.1+p.2)).val < r)).card := by
  let q := request L v r
  let A (a : ℕ) := P.offDiag.filter (fun p => a ≤ key L p ∧ key L p < q.stop a)
  have mem (a : ℕ) (p : G × G) : p ∈ A a ↔
      p ∈ P.offDiag ∧ -(p.1+p.2) ∈ interval L a (q.stop a) := mem_filter
  obtain ⟨_,rule,dj⟩ := describes L v r
  have pair : (↑q.starts : Set ℕ).PairwiseDisjoint A := by
    intro a ha b hb ne
    exact disjoint_left.mpr fun p hp hp' =>
      Set.disjoint_left.mp (dj a ha b hb ne) ((mem a p).mp hp).2 ((mem b p).mp hp').2
  have eq : P.offDiag.filter (fun p => (L.rank (v+p.1+p.2)).val < r) =
      q.starts.biUnion A := by
    ext p
    have test : (L.rank (v+p.1+p.2)).val < r ↔ -(p.1+p.2) ∈ below L v r := by
      change _ ↔ (L.rank (v- -(p.1+p.2))).val < r
      rw [sub_neg_eq_add, add_assoc]
    rw [mem_filter,test,rule,mem_biUnion]
    simp only [mem]
    change _ ∧ (∃ a ∈ q.starts, _ ∈ interval L a (q.stop a)) ↔ _
    grind
  rw [eq,card_biUnion pair]
  exact sum_congr rfl fun a ha => difference L P (q.valid a ha).1.le


/-- Concatenated order of the sum cell. Out-of-cell codes are used only
to make the decoder globally unambiguous. -/
def code (R : Finset G) (v : G) :=
  if v ∈ R then place L R v else R.card + (L.rank v).val

theorem code_lt {R : Finset G} {v : G} (hv : v ∈ R) : code L R v < R.card := by
  rw [code, ite_eq_left hv]
  exact place_lt L hv

theorem code_inj (R : Finset G) : Function.Injective (code L R) := by
  intro v w eq
  by_cases hv : v ∈ R <;> by_cases hw : w ∈ R
  · rw [code,code,ite_eq_left hv,ite_eq_left hw] at eq
    exact place_inj L R hv hw eq
  · have := code_lt L hv
    rw [eq,code,ite_eq_right hw] at this
    omega
  · have := code_lt L hw
    rw [← eq,code,ite_eq_right hv] at this
    omega
  rw [code,code,ite_eq_right hv,ite_eq_right hw] at eq
  exact L.rank.injective (Fin.ext (Nat.add_left_cancel eq))

def cut (R : Finset G) (z : ℕ) := Classical.choose (place_cut L R z)

omit [DecidableEq G] in
theorem cut_le (R : Finset G) (z : ℕ) : cut L R z ≤ Fintype.card G :=
  (Classical.choose_spec (place_cut L R z)).1

theorem code_test {R : Finset G} {v : G} (hv : v ∈ R) (z : ℕ) :
    code L R v < z ↔ (L.rank v).val < cut L R z := by
  rw [code, ite_eq_left hv, ← not_le, ← not_le]
  exact not_congr ((Classical.choose_spec (place_cut L R z)).2 v)

def score (R : Finset G) (x : I → G) (a : Triple I G) :=
  code L R (x a.1 + a.2.1 + a.2.2)

variable {x : I → G} {C : Finset I} {P R : Finset G}

def Encloses (x : I → G) (C : Finset I) (P R : Finset G) : Prop :=
  ∀ i ∈ C, ∀ s ∈ P, ∀ t ∈ P, x i + s + t ∈ R

omit [DecidableEq G] [Fintype G] in
theorem Encloses.mono (e : Encloses x C P R) {C' : Finset I} {P' : Finset G}
    (sc : C' ⊆ C) (sp : P' ⊆ P) : Encloses x C' P' R :=
  fun i hi s hs t ht => e i (sc hi) s (sp hs) t (sp ht)

/-- One evaluation of the cumulative count from a prefix table. The
request depends on the label and the threshold. -/
def evaluate (R : Finset G) (x : I → G) (C : Finset I) (F : ℕ → ℕ) (z : ℕ) :=
  ∑ i ∈ C, (request L (x i) (cut L R z)).read F

theorem evaluate_eq (e : Encloses x C P R) (z : ℕ) :
    evaluate L R x C (partials (table L P)) z = cumulative (C ×ˢ P.offDiag) (score L R x) z := by
  rw [evaluate, cumulative, card_filter, sum_product]
  apply sum_congr rfl
  intro i hi
  rw [request_eq, card_filter]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hs,ht,_⟩ := mem_offDiag.mp hp
  change _ = if code L R (x i+p.1+p.2) < z then 1 else 0
  simp only [code_test L (e i hi _ hs _ ht)]

/-- Count actual reads in the evaluation, two per disjoint interval. -/
def reads (R : Finset G) (x : I → G) (C : Finset I) (z : ℕ) :=
  ∑ i ∈ C, 2 * (request L (x i) (cut L R z)).starts.card

omit [DecidableEq G] in
theorem reads_le (R : Finset G) (x : I → G) (C : Finset I) (z : ℕ) :
    reads L R x C z ≤ C.card * (2*(6*h+1)) := by
  rw [reads, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left 2 (describes L (x i) (cut L R z)).1


/-- Bisection with three prefix sums at a split. The second output counts
the reads along the selected branch. -/
def search (F cost : ℕ → ℕ) (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,0)
  | d+1 =>
      let mid := a+2^d
      let last := mid+2^d
      let center := F mid
      let next := if F last - center ≤ center - F a then a else mid
      let tail := search F cost next d
      (tail.1, cost a + cost mid + cost last + tail.2)

theorem search_first (F cost : ℕ → ℕ) (a d : ℕ) :
    (search F cost a d).1 = bisect F a d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [search, bisect, ih]
    split <;> rfl

theorem search_reads (F cost : ℕ → ℕ) (a d : ℕ) {u : ℕ} (limit : ∀ z, cost z ≤ u) :
    (search F cost a d).2 ≤ 3*u*d := by
  induction d generalizing a with
  | zero => simp [search]
  | succ d ih =>
    simp only [search,Nat.mul_succ]
    specialize ih (if F (a+2^d+2^d) - F (a+2^d) ≤ F (a+2^d) - F a then a else a+2^d)
    have := limit a
    have := limit (a+2^d)
    have := limit (a+2^d+2^d)
    omega

/-- Linear bound on the product of candidate size, search depth and
reflection complexity. This absorbs both logarithms. -/
theorem size_log_square {n m q : ℕ} (pm : 0 < m) (width : 2^q ≤ 2*n) :
    blockSize n m * q^2 ≤ 32*n := by
  let r := (q+1)/2
  have sq : q^3 ≤ 32 * 2^r := by
    calc
      _ ≤ (2*r)^3 := Nat.pow_le_pow_left (by unfold r; omega) _
      _ = 8 * r^3 := by ring
      _ ≤ _ := by have := cube_le_exp r; omega
  have pow : (q^2)^3 ≤ 4096*n := by
    calc
      _ = (q^3)^2 := by ring
      _ ≤ (32*2^r)^2 := Nat.pow_le_pow_left sq _
      _ = 1024 * 2^(r+r) := by rw [pow_add]; ring
      _ ≤ 1024 * 2^(q+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold r; omega))
      _ ≤ _ := by rw [pow_succ]; omega
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ (4*n^2)*(4096*n) := Nat.mul_le_mul (size_cube pm) pow
    _ = 16384 * n^3 := by ring
    _ ≤ 32768 * n^3 := Nat.mul_le_mul_right _ (by decide)
    _ = (32*n)^3 := by ring

/-- The selected axis code and the number of prefix reads, from the
shared pair histogram and the surviving label list. -/
def locate (R : Finset G) (x : I → G) (C : Finset I) (T : ℕ → ℕ) :=
  search (evaluate L R x C (partials T)) (reads L R x C) 0 (Nat.log 2 R.card+1)

omit [DecidableEq G] in
theorem locate_reads {m : ℕ} (pm : 0 < m)
    (ck : C.card ≤ blockSize (Fintype.card G) m) (R : Finset G) (x : I → G) (T : ℕ → ℕ) :
    (locate L R x C T).2 ≤ 1344 * Fintype.card G := by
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
  calc
    _ ≤ 3*(C.card * (2*(6*h+1))) * (Nat.log 2 R.card+1) :=
      search_reads _ _ _ _ (reads_le L R x C)
    _ ≤ 3*(blockSize n m * (14*q))*q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul ck (by omega))) log
    _ = 42*(blockSize n m * q^2) := by ring
    _ ≤ 42*(32*n) := Nat.mul_le_mul_left _ (size_log_square pm small)
    _ = _ := by unfold n; ring


variable {L} {m k : ℕ} {w : Window x m k}

/-- Each window keeps the order induced by one fixed ladder on a cell of
at most two bands. The same description survives every deletion. -/
structure Planned (L : Ladder G h c) (w : Window x m k)
    (C : Finset I) (P R : Finset G) : Prop where
  bands : Bands L (↑R : Set G)
  encloses : Encloses x C P R
  base : w.start = 0
  levels : w.levels = Nat.log 2 R.card+1
  order : w.score = score L R x

theorem Planned.mono (plan : Planned L w C P R)
    {C' : Finset I} {P' : Finset G} (sc : C' ⊆ C) (sp : P' ⊆ P) :
    Planned L w C' P' R :=
  { plan with encloses := plan.encloses.mono sc sp }

theorem Planned.fits (plan : Planned L w C P R) : w.Fits C P := by
  intro a ha
  obtain ⟨hi,hp⟩ := mem_product.mp ha
  obtain ⟨hs,ht,_⟩ := mem_offDiag.mp hp
  have inside := plan.encloses _ hi _ hs _ ht
  rw [plan.base,plan.levels,plan.order,zero_add]
  exact ⟨Nat.zero_le _, (code_lt L inside).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)⟩

/-- The selected code agrees exactly with the bisection performed by
`Rounds`, including its tie convention. -/
theorem Planned.target (plan : Planned L w C P R) :
    (locate L R x C (table L P)).1 = w.target C P := by
  rw [locate,search_first,Window.target,plan.base,plan.levels,plan.order]
  rw [funext (evaluate_eq L plan.encloses)]

/-- Choose a common ladder partition for labels and holes, then rank
the entire triple-sum cell. Its bands come from the partition plan,
independently of which triples are actually present. -/
theorem window (L : Ladder G h c) (x : I → G) (Y : Finset I) (F : Finset G)
    (cy : Y.card = m) (cf : F.card = m) (three : 3 ≤ m)
    (hk : k = blockSize (Fintype.card G) m) :
    ∃ C ⊆ Y, ∃ P ⊆ F, C.card = k ∧ P.card = k ∧
      ∃ (R : Finset G) (w : Window x m k), Planned L w C P R := by
  classical
  have mn : m ≤ Fintype.card G := cf.ge.trans (card_le_univ F)
  have kp : 0 < k := by rw [hk]; exact lt_of_lt_of_le (by decide : 0 < 2) (size_two mn three)
  have km : k ≤ m := hk ▸ size_le
  obtain ⟨J,_,H,_,_,⟨D⟩⟩ :=
    Ranks.partition L ((Nat.one_le_div_iff kp).mpr km) ((Nat.div_le_self _ _).trans mn)
  have enough := Nat.div_mul_le_self m k
  obtain ⟨C,hc,cc,i,inc⟩ := D.select Y x (p:=k) (by omega)
  obtain ⟨P,hp,cp,j,inp⟩ := D.select F id (p:=k) (by omega)
  let A := Set.image2 (·+·) (Set.image2 (·+·) (D.part j) (D.part j)) (D.part i)
  let R := A.toFinset
  have asSet : (↑R : Set G) = A := Set.coe_toFinset _
  have enc : Encloses x C P R := by
    intro z hz s hs t ht
    change x z+s+t ∈ (↑R : Set G)
    rw [asSet]
    exact ⟨s+t,⟨s,inp s hs,t,inp t ht,rfl⟩,x z,inc z hz,(add_comm (s+t) (x z)).trans (add_assoc (x z) s t).symm⟩
  have bands : Bands L (↑R : Set G) := by rw [asSet]; exact (D.triple_budget j j i).2
  have cap : (m/k+1)*R.card ≤ 12*Fintype.card G := by
    rw [← Set.ncard_coe_finset, asSet]
    exact (D.triple_budget j j i).1
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨s,hs⟩ := card_pos.mp (by omega : 0 < P.card)
  have pos := card_pos.mpr (show R.Nonempty from ⟨_,enc z hz s hs s hs⟩)
  let d := Nat.log 2 R.card + 1
  have high : 2^d ≤ 2*R.card := by
    unfold d
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pos.ne')
  have narrow : m*2^d ≤ 24*Fintype.card G*k := by
    calc
      _ ≤ (k*(m/k+1))*(2*R.card) := Nat.mul_le_mul (Nat.lt_mul_div_succ _ kp).le high
      _ = 2*((m/k+1)*R.card)*k := by ring
      _ ≤ 2*(12*Fintype.card G)*k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
      _ = _ := by ring
  have cheap : k*d ≤ 5*Fintype.card G := by
    rw [hk]
    exact size_depth (by omega) (high.trans ((Nat.mul_le_mul_left 2 (card_le_univ R)).trans
      (by omega)))
  let decode := Function.invFun (code L R)
  have shared : ∀ y, Common x (decode y) (fun a => score L R x a = y) := by
    intro y a ha
    change score L R x a = y at ha
    rw [← ha]
    exact (Function.leftInverse_invFun (code_inj L R) _).symm
  exact ⟨C,hc,P,hp,cc,cp,R,⟨score L R x,decode,0,d,shared,narrow,cheap⟩,
    bands,enc,rfl,rfl,rfl⟩

end ModularGame.Ranked
