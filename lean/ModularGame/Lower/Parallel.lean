import ModularGame.Lower.Rays

/-!
# Alternating predecessor searches

A race is a lookup transcript. Each complete round looks at the two
predecessors in order. A miss ends the search immediately, with no lookup
on the second side after a first-side miss. We record the path to reverse,
the side it belongs to, and the number of lookups including the miss.
-/

open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower

variable {I G : Type*} [AddCommGroup G]
    {M : Matching I G} {x : I → G} {h s t u v : G} {A B : List I} {i : I} {p : G × G}

inductive Race (M : Matching I G) (x : I → G) (h : G) : G → G → Bool → List I → ℕ → Prop
  | left {s t : G} (stop : ∀ i ∈ M.used, M.head x h i ≠ s) :
      Race M x h s t true [] 1
  | right {s t : G} {i : I} (hi : i ∈ M.used) (si : M.head x h i = s)
      (stop : ∀ j ∈ M.used, M.head x h j ≠ t) :
      Race M x h s t false [] 2
  | both {s t : G} {i j : I} (hi : i ∈ M.used) (si : M.head x h i = s)
      (hj : j ∈ M.used) (tj : M.head x h j = t) {b : Bool} {L : List I} {k : ℕ}
      (tail : Race M x h (M.src i) (M.src j) b L k) :
      Race M x h s t b ((if b then i else j)::L) (k+2)

theorem Race.unique (ok : M.Valid x) {b b' : Bool} {k k' : ℕ}
    (r : Race M x h s t b A k) (r' : Race M x h s t b' B k') :
    b=b' ∧ A=B ∧ k=k' := by
  induction r generalizing b' B k' with
  | left stop =>
    cases r' with
    | left => exact ⟨rfl,rfl,rfl⟩
    | right hi si => exact (stop _ hi si).elim
    | both hi si => exact (stop _ hi si).elim
  | right hi si stop =>
    cases r' with
    | left no => exact (no _ hi si).elim
    | right => exact ⟨rfl,rfl,rfl⟩
    | both _ _ hj tj => exact (stop _ hj tj).elim
  | @both _ _ i j hi si hj tj b L k _ ih =>
    cases r' with
    | left no => exact (no _ hi si).elim
    | right _ _ no => exact (no _ hj tj).elim
    | @both _ _ i' j' hi' si' hj' tj' _ K k'' tail =>
      have ei : i = i' := ok.head_inj h hi hi' (si.trans si'.symm)
      have ej : j = j' := ok.head_inj h hj hj' (tj.trans tj'.symm)
      subst i' j'
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

theorem race_of_traces (q : M.Trace x h s A u) (q' : M.Trace x h t B v) :
    Race M x h s t (decide (A.length ≤ B.length)) (if A.length ≤ B.length then A else B)
      (if A.length ≤ B.length then 2*A.length+1 else 2*B.length+2) := by
  induction q generalizing t B with
  | done stop =>
    simpa using (Race.left (t:=t) stop)
  | step hi _ ih =>
    cases q' with
    | done stop => simpa using Race.right hi rfl stop
    | @step j hj B v tail =>
      have r := ih tail
      split_ifs at r with le
      · simp [le,Nat.mul_add] at r ⊢
        convert Race.both hi rfl hj rfl r using 1
        simp
      · simp [le,Nat.mul_add] at r ⊢
        convert Race.both hi rfl hj rfl r using 1
        simp

/-- Count both sides up to the first unsuccessful lookup. -/
def probes (M : Matching I G) (x : I → G) (i : I) (p : G × G) : ℕ :=
  if M.toll x i p ≤ M.toll x i p.swap then 2*M.toll x i p+1 else 2*M.toll x i p.swap+2

theorem probes_bounds : 2*short M x (x i) p+1 ≤ probes M x i p ∧
    probes M x i p ≤ 2*short M x (x i) p+2 := by
  change 2*min (M.toll x i p) (M.toll x i p.swap)+1 ≤ _ ∧
    _ ≤ 2*min (M.toll x i p) (M.toll x i p.swap)+2
  unfold probes
  split_ifs <;> omega

variable [Fintype G] [DecidableEq G] [DecidableEq I]

theorem race (ok : M.Valid x) (hp : p ∈ M.holes.offDiag) (i : I) :
    ∃ L, Race M x (x i+p.1+p.2) p.1 p.2
        (decide (M.toll x i p ≤ M.toll x i p.swap)) L (probes M x i p) ∧
      L.toFinset = M.path x (x i+p.1+p.2) (choosePair M x i p).1 ∧
      L.Nodup ∧ L.length = short M x (x i) p := by
  obtain ⟨hs,ht,_⟩ := mem_offDiag.mp hp
  have fs := mem_holes.mp hs
  have ft := mem_holes.mp ht
  obtain ⟨A,u,q⟩ := trace_exists ok fs (x i+p.1+p.2)
  obtain ⟨B,v,q'⟩ := trace_exists ok ft (x i+p.1+p.2)
  have a : A.length = M.toll x i p := q.length_eq ok fs
  have b : B.length = M.toll x i p.swap := by
    simp only [toll,Prod.fst_swap,Prod.snd_swap,add_right_comm (x i) p.2 p.1]
    exact q'.length_eq ok ft
  have run := race_of_traces q q'
  rw [a,b] at run
  refine ⟨_,run,?_⟩
  rw [← toll_choosePair,choosePair]
  split_ifs
  · exact ⟨q.toFinset_eq ok fs,q.nodup ok fs,a⟩
  · exact ⟨q'.toFinset_eq ok ft,q'.nodup ok ft,b⟩


omit [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem probes_pair : probes M x i p + probes M x i p.swap ≤ 4*short M x (x i) p+3 := by
  change _ ≤ 4*min (M.toll x i p) (M.toll x i p.swap)+3
  simp only [probes,Prod.swap_swap]
  split_ifs <;> omega

variable [Fintype I]

theorem probes_sum (M : Matching I G) (x : I → G) :
    let S := ∑ z ∈ choices M, (probes M x z.1 z.2 : ℝ)
    let C := ∑ z ∈ choices M, (short M x (x z.1) z.2 : ℝ)
    2*C+(choices M).card ≤ S ∧ 2*S ≤ 4*C+3*(choices M).card := by
  let f (z : I × G × G) := (probes M x z.1 z.2 : ℝ)
  let c (z : I × G × G) := (short M x (x z.1) z.2 : ℝ)
  have sw : (∑ z ∈ choices M, f (z.1,z.2.swap)) = ∑ z ∈ choices M, f z := by
    rw [choices,sum_product,sum_product]
    exact sum_congr rfl fun i _ => Binary.swap_pairs _ (fun p => f (i,p))
  have lo : ∑ z ∈ choices M, (2*c z+1) ≤ ∑ z ∈ choices M, f z := by
    refine sum_le_sum fun z _ => ?_
    dsimp only [c,f]
    exact_mod_cast (probes_bounds (M:=M) (x:=x) (i:=z.1) (p:=z.2)).1
  have hi : ∑ z ∈ choices M, (f z + f (z.1,z.2.swap)) ≤
      ∑ z ∈ choices M, (4*c z+3) := by
    refine sum_le_sum fun z _ => ?_
    dsimp only [c,f]
    exact_mod_cast probes_pair (M:=M) (x:=x) (i:=z.1) (p:=z.2)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at lo
  rw [sum_add_distrib,sw,← two_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      mul_comm _ (3:ℝ)] at hi
  exact ⟨lo,hi⟩

/-- Two cost columns for the same random tree. The first is the length
of every reversed path, the second is the number of predecessor probes. -/
inductive ProbePlan (x : I → G) : Matching I G → ℝ → ℝ → Prop
  | leaf {M : Matching I G} (one : M.pending.card=1) : ProbePlan x M 0 0
  | node {M : Matching I G} (two : 1 < M.holes.card) {c q : I × G × G → ℝ}
      (children : ∀ z ∈ choices M, ProbePlan x (takeShort M x z.1 z.2) (c z) (q z)) :
      ProbePlan x M ((∑ z ∈ choices M, ((short M x (x z.1) z.2 : ℝ) + c z)) /
        (choices M).card) ((∑ z ∈ choices M, ((probes M x z.1 z.2 : ℝ) + q z)) / (choices M).card)

variable {c q : ℝ}
theorem ProbePlan.short (plan : ProbePlan x M c q) : ShortPlan x M c := by
  induction plan with
  | leaf one => exact .leaf one
  | node two _ ih => exact .node two ih

theorem ShortPlan.probes (plan : ShortPlan x M c) : ∃ q, ProbePlan x M c q := by
  induction plan with
  | leaf one => exact ⟨_,.leaf one⟩
  | @node M two c _ ih =>
    have h : ∀ z, ∃ q, z ∈ choices M → ProbePlan x (takeShort M x z.1 z.2) (c z) q := by
      intro z
      by_cases hz : z ∈ choices M
      · obtain ⟨q,hq⟩ := ih z hz
        exact ⟨q,fun _ => hq⟩
      · exact ⟨0,fun h => (hz h).elim⟩
    choose q hq using h
    exact ⟨_,.node two hq⟩


/-- Conditional on the unordered pair the last round costs at most 3/2 probes
in expectation, since either order wins immediately on equal lengths. -/
theorem ProbePlan.bounds (plan : ProbePlan x M c q) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) :
    2*c+(M.holes.card-(1:ℝ)) ≤ q ∧ 2*q ≤ 4*c+3*(M.holes.card-(1:ℝ)) := by
  induction plan with
  | leaf one =>
    rw [← ok.pending_holes card,one]
    norm_num
  | @node M two c q _ ih =>
    have ne : M.pending.Nonempty := card_pos.mp (by rw [ok.pending_holes card]; omega)
    have pos : (0:ℝ) < (choices M).card := denom_pos two ne
    have sub (z) (hz : z ∈ choices M) :
        2*c z+(M.holes.card-(2:ℝ)) ≤ q z ∧ 2*q z ≤ 4*c z+3*(M.holes.card-(2:ℝ)) := by
      obtain ⟨hi,hp⟩ := mem_product.mp hz
      have step := takeShort_exec ok (mem_pending.mp hi) hp
      have bound := ih z hz (step.valid ok)
      rw [takeShort,draw_holes ok (mem_pending.mp hi) (choosePair_mem hp x _),
          Nat.cast_sub (by omega),Nat.cast_one] at bound
      rwa [show (M.holes.card:ℝ)-1-1=M.holes.card-(2:ℝ) by ring] at bound
    have lo := sum_le_sum (s:=choices M) (fun z hz => (sub z hz).1)
    have hi := sum_le_sum (s:=choices M) (fun z hz => (sub z hz).2)
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at lo
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at hi
    obtain ⟨initLo,initHi⟩ := probes_sum M x
    rw [sum_add_distrib,sum_add_distrib]
    constructor <;> field_simp <;> linarith

theorem ProbePlan.expected (plan : ProbePlan x M c q) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) {f : ℕ}
    (multi : ∀ a, (univ.filter fun i => x i = a).card ≤ f) :
    q ≤ 16 * (Fintype.card G : ℝ) ^ (4/3 : ℝ) * (f : ℝ) ^ (1/3 : ℝ)
      + 3/2*(M.holes.card-(1:ℝ)) := by
  have bound := plan.short.expected ok card multi
  linarith only [bound,(plan.bounds ok card).2]

end ModularGame.Lower
