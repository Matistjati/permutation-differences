import ModularGame.Ranks.Schedule

/-!
# Table maintenance and candidate lookup

In the ordered-pair convention a single deletion removes two contributions
per surviving hole, at the rank of the negated sum. Thus the same table
supports both the prefix search and all intermediate greedy tests, even
before a batch is committed.
-/
open Finset
noncomputable section
namespace ModularGame.Ranked
open Convolution

variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {h c : ℕ} (L : Ladder G h c) {P : Finset G} {s : G}

/-- Remove the two directions of the pair with each surviving hole. -/
def dropOne (P : Finset G) (s : G) (T : ℕ → ℕ) (r : ℕ) :=
  T r - 2*((P.erase s).filter (fun t => key L (s,t) = r)).card

theorem drop_eq (hs : s ∈ P) : dropOne L P s (table L P) = table L (P.erase s) := by
  funext r
  let V := P.erase s
  let U := V.filter (fun t => key L (s,t) = r)
  let A := V.offDiag.filter (fun p => key L p = r)
  let B := U.image (fun t => (s,t))
  let D := U.image (fun t => (t,s))
  have memA (a b : G) : (a,b) ∈ A ↔
      (a ≠ s ∧ a ∈ P) ∧ (b ≠ s ∧ b ∈ P) ∧ a ≠ b ∧ key L (a,b) = r := by
    simp [A,V,and_assoc]
  have memB (a b : G) : (a,b) ∈ B ↔
      s = a ∧ b ≠ s ∧ b ∈ P ∧ key L (s,b) = r := by
    simp [B,U,V,and_assoc, and_comm]
  have memD (a b : G) : (a,b) ∈ D ↔
      s = b ∧ a ≠ s ∧ a ∈ P ∧ key L (s,a) = r := by
    simp [D,U,V,and_assoc, and_comm]
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    exact ((memA a b).mp ha).1.1 ((memB a b).mp hb).1.symm
  have abd : Disjoint (A ∪ B) D := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ hp hd
    have eq := ((memD a b).mp hd).1.symm
    rcases mem_union.mp hp with ha|hb
    · exact ((memA a b).mp ha).2.1.1 eq
    exact ((memB a b).mp hb).2.1 eq
  have cb : B.card = U.card :=
    card_image_of_injective _ (fun a b e => congrArg Prod.snd e)
  have cd : D.card = U.card :=
    card_image_of_injective _ (fun a b e => congrArg Prod.fst e)
  have eq : P.offDiag.filter (fun p => key L p = r) = A ∪ B ∪ D := by
    ext ⟨a,b⟩
    rw [mem_filter,mem_offDiag,mem_union,mem_union,memA,memB,memD]
    have sym : key L (a,b) = key L (b,a) := by simp only [key, add_comm a b]
    dsimp only
    grind
  have count : table L P r = A.card + 2*U.card := by
    rw [table,eq,card_union_of_disjoint abd,card_union_of_disjoint ab,cb,cd]
    omega
  change table L P r - 2*U.card = A.card
  omega

omit [DecidableEq G] in
/-- An empty histogram entry means that the axis has no partner pair
remaining. A nonempty entry can be witnessed by scanning first holes
and testing the unique possible partner for membership. -/
theorem lookup (P : Finset G) (v a : G) :
    0 < table L P (L.rank (v-a)).val ↔
      ∃ s ∈ P, a-v-s ∈ P ∧ s ≠ a-v-s := by
  rw [table,card_pos]
  constructor
  · rintro ⟨⟨s,t⟩,hp⟩
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp hm
    have e : -(s+t) = v-a := L.rank.injective (Fin.ext he)
    have st : a-v = s+t := by
      rw [← neg_sub v a, ← e, neg_neg]
    rw [st]
    exact ⟨s,hs,by simpa using ht,by simpa using ne⟩
  rintro ⟨s,hs,ht,ne⟩
  refine ⟨(s,a-v-s),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs,ht,ne⟩,?_⟩⟩
  simp [key]


/-- The extra guard also treats an empty padded cell as empty. -/
def present (R : Finset G) (v a : G) (r : ℕ) (T : ℕ → ℕ) : Prop :=
  code L R a = r ∧ 0 < T (L.rank (v-a)).val

variable {L} {R : Finset G} {x : I → G} {m k : ℕ} {w : Window x m k}
  {C₀ : Finset I} {P₀ : Finset G}

theorem Planned.partner (p : Planned L w C₀ P₀ R) {i : I} {s t : G} :
    w.accept C₀ P₀ (i,s,t) ↔
      code L R (w.axis C₀ P₀) = w.target C₀ P₀ ∧ t = w.axis C₀ P₀ - x i - s := by
  constructor
  · intro yes
    have eq : x i + s + t = w.axis C₀ P₀ := w.same C₀ P₀ _ yes
    rw [Window.accept,p.order] at yes
    rw [← eq]
    exact ⟨yes,by simp [add_assoc]⟩
  rintro ⟨test,rfl⟩
  rw [Window.accept,p.order]
  change code L R (x i+s+(w.axis C₀ P₀-x i-s)) = w.target C₀ P₀
  rwa [add_assoc,add_sub_cancel,add_sub_cancel]

theorem Planned.present (p : Planned L w C₀ P₀ R) (i : I) (P : Finset G) :
    present L R (x i) (w.axis C₀ P₀) (w.target C₀ P₀) (table L P) ↔
      ∃ s ∈ P, ∃ t ∈ P, s ≠ t ∧ w.accept C₀ P₀ (i,s,t) := by
  rw [Ranked.present,lookup]
  constructor
  · rintro ⟨test,s,hs,ht,ne⟩
    exact ⟨s,hs,_,ht,ne,p.partner.mpr ⟨test,rfl⟩⟩
  rintro ⟨s,hs,t,ht,ne,yes⟩
  obtain ⟨test,rfl⟩ := p.partner.mp yes
  exact ⟨test,s,hs,ht,ne⟩

variable [DecidableEq I]

/-- A table scan reads one entry per candidate. On a hit it charges one
pass for identifying a partner and two passes for the two deletions.
The updated table is passed to the next candidate. -/
inductive Selection (L : Ladder G h c) (R : Finset G) (x : I → G) (a : G) (r : ℕ) :
    Finset I → Finset G → (ℕ → ℕ) → Finset (Triple I G) → (ℕ → ℕ) → ℕ → Prop
  | nil (P : Finset G) (T : ℕ → ℕ) : Selection L R x a r ∅ P T ∅ T 0
  | skip {C : Finset I} {P : Finset G} {T U : ℕ → ℕ} {B : Finset (Triple I G)} {i : I} {u : ℕ}
      (hi : i ∉ C) (miss : ¬present L R (x i) a r T)
      (next : Selection L R x a r C P T B U u) :
      Selection L R x a r (insert i C) P T B U (1+u)
  | take {C : Finset I} {P : Finset G} {T U : ℕ → ℕ} {B : Finset (Triple I G)}
      {i : I} {s t : G} {u : ℕ} (hi : i ∉ C) (hit : present L R (x i) a r T)
      (hs : s ∈ P) (ht : t ∈ P) (ne : s ≠ t) (pair : t = a - x i - s)
      (next : Selection L R x a r C ((P.erase s).erase t)
        (dropOne L (P.erase s) t (dropOne L P s T)) B U u) :
      Selection L R x a r (insert i C) P T (insert (i,s,t) B) U (1+3*P.card+u)

omit [AddCommGroup G] [Fintype G] in
private theorem remove_slots (P : Finset G) (B : Finset (Triple I G)) (i : I) (s t : G) :
    P \ slots (insert (i,s,t) B) = ((P.erase s).erase t) \ slots B := by
  ext u
  simp [slots]
  tauto

/-- Every valid greedy scan can use the histogram, without changing its
order or its choices, and leaves the exact histogram for the next batch. -/
theorem Planned.selection (p : Planned L w C₀ P₀ R) {C : Finset I} {B : Finset (Triple I G)}
    (scan : Scan (w.accept C₀ P₀) C P B) :
    ∃ u, Selection L R x (w.axis C₀ P₀) (w.target C₀ P₀) C P (table L P)
      B (table L (P \ slots B)) u ∧ u ≤ C.card + 3*P.card*B.card := by
  induction scan with
  | nil P =>
    have empty : slots (∅ : Finset (Triple I G)) = ∅ := by simp [slots]
    rw [empty,sdiff_empty]
    exact ⟨_,.nil P _, Nat.zero_le _⟩
  | @skip C P B i hi no _ ih =>
    obtain ⟨u,next,le⟩ := ih
    refine ⟨_,.skip hi (mt (p.present i P).mp no) next,?_⟩
    rw [card_insert_of_notMem hi]
    omega
  | @take C P B i s t hi hs ht ne yes tail ih =>
    obtain ⟨u,next,le⟩ := ih
    have fresh : (i,s,t) ∉ B := fun h => hi (tail.members _ h).1
    have cap : ((P.erase s).erase t).card ≤ P.card :=
      card_le_card ((erase_subset _ _).trans (erase_subset _ _))
    have hit := (p.present i P).mpr ⟨s,hs,t,ht,ne,yes⟩
    rw [remove_slots]
    refine ⟨1+3*P.card+u,.take hi hit hs ht ne (p.partner.mp yes).2 ?_,?_⟩
    · rw [drop_eq L hs,drop_eq L (mem_erase.mpr ⟨ne.symm,ht⟩)]
      exact next
    rw [card_insert_of_notMem hi,card_insert_of_notMem fresh,Nat.mul_succ]
    have := Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left 3 cap)
    omega


theorem partials_succ (T : ℕ → ℕ) (r : ℕ) :
    partials T (r+1) = partials T r + T r := sum_range_succ _ _

omit [DecidableEq G] in
theorem partials_le (L : Ladder G h c) (P : Finset G) (r : ℕ) :
    partials (table L P) r ≤ P.card^2 := by
  rw [partials_eq, cumulative]
  exact (card_filter_le _ _).trans (by rw [offDiag_card,pow_two]; omega)

/-- A block with a threaded histogram. One prefix scan consumes the
current histogram and every successful greedy test updates it. -/
inductive Maintains (L : Ladder G h c) (R : Finset G) (w : Window x m k) :
    Matching I G → Finset I → Finset G → (ℕ → ℕ) → Matching I G →
      ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | stop {M : Matching I G} {C : Finset I} {P : Finset G} {T : ℕ → ℕ}
      (done : ¬Active k P) : Maintains L R w M C P T M 0 0 0 0 0
  | step {M N : Matching I G} {C : Finset I} {P : Finset G} {B : Finset (Triple I G)}
      {T U : ℕ → ℕ} {d b l u v f g : ℕ}
      (active : Active k P) (plan : Planned L w C P R)
      (found : locate L R x C T = (w.target C P,v))
      (scan : Selection L R x (w.axis C P) (w.target C P) C P T B U f)
      (rest : Maintains L R w (Matching.runBatch x (w.axis C P) M B.toList)
        (C \ indices B) (P \ slots B) U N d b l u g) :
      Maintains L R w M C P T N (B.card + d) (1 + b)
        (M.batchWork x (w.axis C P) B + l) (v+u) (f+g)

variable {C : Finset I} {M N : Matching I G} {d b l u : ℕ}

/-- The first histogram is built once. All subsequent bisections use
the table left by the preceding scan. The extra annotation counts
candidate tests, partner scans and updates. -/
theorem Passes.maintained (p : Passes L R w M C P N d b l u)
    (ck : C.card ≤ k) (pk : P.card ≤ k) :
    ∃ f, Maintains L R w M C P (table L P) N d b l u f ∧ f ≤ b*k + 3*k*d := by
  induction p with
  | stop done => exact ⟨_,.stop done,Nat.zero_le _⟩
  | @step M N C P B d b l u v active plan found scan _ ih =>
    obtain ⟨g,tail,cost⟩ := ih ((card_le_card sdiff_subset).trans ck)
      ((card_le_card sdiff_subset).trans pk)
    obtain ⟨f,sel,work⟩ := plan.selection scan
    refine ⟨_,.step active plan found sel tail,?_⟩
    have := Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left 3 pk)
    rw [add_mul,one_mul,mul_add]
    omega

/-- All prefix rebuilds, pair-table construction, bisection reads and
greedy scans are affordable under a constant multiple of `charge`. -/
theorem Passes.budget (p : Passes L R w M C P N d b l u)
    (pm : 0 < m) (hk : k = blockSize (Fintype.card G) m)
    (ck : C.card ≤ k) (pk : P.card ≤ k) :
    ∃ f, Maintains L R w M C P (table L P) N d b l u f ∧
      P.offDiag.card + b*Fintype.card G + u + f + l ≤
        1347 * charge (Fintype.card G) k w.levels d b l := by
  obtain ⟨f,mnt,work⟩ := p.maintained ck pk
  refine ⟨f,mnt,?_⟩
  have pairs : P.offDiag.card ≤ k^2 := by
    rw [offDiag_card,pow_two]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul pk pk)
  have := p.reads pm hk ck
  unfold charge
  rw [mul_add b, mul_add b, mul_add d, mul_one, mul_comm d k]
  rw [mul_assoc 3] at work
  omega

end ModularGame.Ranked
