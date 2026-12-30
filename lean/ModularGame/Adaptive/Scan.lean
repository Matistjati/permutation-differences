import ModularGame.Adaptive.Threshold

/-!
# Computing the support size and the frequent-value threshold

A pass over the indexed input builds one histogram. A pass over the
value domain pushes each value onto the list headed by its count.
Reading the positive buckets in descending order gives the support,
on which a running prefix sum finds the least qualifying index.

The model charges indexed reads and writes, list operations and scalar
arithmetic. Function.update represents a single table write. The
initialisation cost covers every frequency cell and every bucket head.
Enumerating the two finite index sets is charged separately. The
counts attached to the recursions include their loop control.
-/

open Finset
noncomputable section
namespace ModularGame.InputScan
open Adaptive Support

structure Meter (α : Type*) where
  value : α
  work : ℕ

variable {I G : Type*}

/-- Initialise one zero counter per possible value. Each item takes
seven units for the list step, input read and counter increment. -/
def tally [DecidableEq G] [Fintype G] (x : I → G) : List I → Meter (G → ℕ)
  | [] => ⟨fun _ => 0, Fintype.card G⟩
  | i::L =>
    let t := tally x L
    let v := x i
    ⟨Function.update t.value v (t.value v + 1), t.work + 7⟩

/-- Allocate the n+1 bucket heads and push each value once. Zero counts
also have a bucket, which is skipped during collection. -/
def buckets (n : ℕ) (f : G → ℕ) : List G → Meter (ℕ → List G)
  | [] => ⟨fun _ => [], n + 1⟩
  | v::L =>
    let b := buckets n f L
    let k := f v
    ⟨Function.update b.value k (v :: b.value k), b.work + 7⟩

/-- Four units per bucket and four per list entry cover reading,
copying and measuring the lists. Each append copies its left argument. -/
def collect (b : ℕ → List G) : ℕ → Meter (List G)
  | 0 => ⟨[], 1⟩
  | k+1 =>
    let t := collect b k
    let block := b (k+1)
    ⟨block ++ t.value, t.work + 4 + 4 * block.length⟩

/-- After j entries with sum a, either stop at a qualifying prefix or
read one more count. The full support is known to qualify. -/
def advance (n : ℕ) (f : G → ℕ) : List G → ℕ → ℕ → Meter ℕ
  | [], j, _ => ⟨j,1⟩
  | v::L, j, a =>
    if n ≤ a * j then ⟨j,4⟩ else
      let p := advance n f L (j+1) (a + f v)
      ⟨p.value, p.work + 8⟩

structure Output (G : Type*) where
  table : G → ℕ
  order : List G
  j : ℕ
  s : ℕ
  work : ℕ

/-- Build and retain the frequency table. In addition to the four
passes, allow two operations per enumerated index or value, two per
entry of the final length count, and ten fixed operations. -/
def run [Fintype I] [DecidableEq G] [Fintype G] (x : I → G) : Output G :=
  let n := Fintype.card I
  let f := tally x univ.toList
  let b := buckets n f.value univ.toList
  let r := collect b.value n
  let p := advance n f.value r.value 0 0
  let s := r.value.length
  ⟨f.value, r.value, p.value, s,
    f.work + b.work + r.work + p.work + 2 * (n + Fintype.card G + s) + 10⟩

section Counts
variable [DecidableEq G] [Fintype G] [DecidableEq I]

omit [DecidableEq I] in
theorem tally_work (x : I → G) (L : List I) :
    (tally x L).work = Fintype.card G + 7 * L.length := by
  induction L with
  | nil => simp [tally]
  | cons i L ih => simp only [tally, List.length_cons, ih]; omega

theorem tally_eq (x : I → G) (L : List I) (nd : L.Nodup) :
    (tally x L).value = freq L.toFinset x := by
  induction L with
  | nil => funext v; simp [tally, freq]
  | cons i L ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    funext v
    have out : i ∉ L.toFinset.filter (fun j => x j = v) := by simp [hi]
    simp only [tally, ih nd, Function.update_apply, List.toFinset_cons, freq, filter_insert]
    by_cases h : x i = v
    · simp [h, card_insert_of_notMem out]
    · simp [h, Ne.symm h]

theorem table_eq [Fintype I] (x : I → G) : (run x).table = freq univ x := by
  simpa only [run, toList_toFinset] using tally_eq x univ.toList (nodup_toList _)

end Counts

theorem buckets_work (n : ℕ) (f : G → ℕ) (L : List G) :
    (buckets n f L).work = n + 1 + 7 * L.length := by
  induction L with
  | nil => simp [buckets]
  | cons v L ih => simp only [buckets, List.length_cons, ih]; omega

/-- This filter identity specifies the content of a bucket. The
algorithm performs only the single pass in buckets. -/
theorem buckets_eq (n : ℕ) (f : G → ℕ) (L : List G) (k : ℕ) :
    (buckets n f L).value k = L.filter (fun v => decide (f v = k)) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    by_cases h : f v = k
    · subst k
      simp [buckets, ih]
    · simp [buckets, Function.update_of_ne (Ne.symm h), h, ih]

theorem collect_work (b : ℕ → List G) (n : ℕ) :
    (collect b n).work = 1 + 4*n + 4*(collect b n).value.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [collect, List.length_append, ih]; omega

theorem advance_bounds (n : ℕ) (f : G → ℕ) (L : List G) (j a : ℕ) :
    j ≤ (advance n f L j a).value ∧
    (advance n f L j a).value ≤ j + L.length ∧
    (advance n f L j a).work ≤ 1 + 8 * L.length := by
  induction L generalizing j a with
  | nil => simp [advance]
  | cons v L ih =>
    have tmp := ih (j+1) (a+f v)
    rw [advance, List.length_cons]
    split <;> dsimp <;> omega

/-- For a proper prefix the stopping test is monotone, so one running
sum finds the first successful prefix. -/
theorem advance_le (n : ℕ) (f : G → ℕ) (L : List G) (j a i : ℕ) (lt : i < L.length) :
    (advance n f L j a).value ≤ j+i ↔
      n ≤ (a + ((L.take i).map f).sum) * (j+i) := by
  induction L generalizing j a i with
  | nil => simp at lt
  | cons v L ih =>
    rw [advance]
    split
    next yes =>
      exact iff_of_true (Nat.le_add_right _ _)
        (yes.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    next no =>
      cases i with
      | zero =>
        have low := (advance_bounds n f L (j+1) (a+f v)).1
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
        exact iff_of_false (by omega) no
      | succ i =>
        have branch := ih (j+1) (a+f v) i (by simpa using lt)
        simpa only [List.take_succ_cons, List.map_cons, List.sum_cons,
          Nat.add_assoc, Nat.add_comm 1 i] using branch

section Ranked
variable [Fintype G]

/-- Collecting buckets k down to one lists exactly the values whose
counts are in that range, in nonincreasing order. -/
theorem collected (n : ℕ) (f : G → ℕ) (k : ℕ) :
    let L := (collect (buckets n f univ.toList).value k).value
    L.Nodup ∧ L.Pairwise (fun a b => f b ≤ f a) ∧
      ∀ a, a ∈ L ↔ 0 < f a ∧ f a ≤ k := by
  induction k with
  | zero => simp [collect]; exact fun _ h => Nat.ne_of_gt h
  | succ k ih =>
    obtain ⟨nd,sorted,mem⟩ := ih
    let B := (buckets n f univ.toList).value (k+1)
    have bmem (a : G) : a ∈ B ↔ f a = k+1 := by simp [B,buckets_eq]
    have bnd : B.Nodup := by
      unfold B
      rw [buckets_eq]
      exact List.Nodup.filter _ (nodup_toList _)
    have bs : B.Pairwise (fun a b => f b ≤ f a) := by
      change B.Pairwise (· ≠ ·) at bnd
      exact bnd.imp_of_mem fun {a b} ha hb _ => by rw [(bmem a).mp ha, (bmem b).mp hb]
    intro L
    change (B ++ _).Nodup ∧ (B ++ _).Pairwise _ ∧ ∀ a, a ∈ B ++ _ ↔ _
    refine ⟨List.nodup_append.mpr ⟨bnd,nd,?_⟩,
      List.pairwise_append.mpr ⟨bs,sorted,?_⟩,?_⟩
    · intro a ha b hb eq
      subst b
      have := (bmem a).mp ha
      have := (mem a).mp hb
      omega
    · intro a ha b hb
      have := (bmem a).mp ha
      have := (mem b).mp hb
      omega
    · intro a
      rw [List.mem_append, bmem, mem]
      omega

end Ranked

variable [DecidableEq G] [DecidableEq I] [Fintype G] [Fintype I]

/-- All bucket writes address one of the n+1 allocated heads. -/
theorem address (x : I → G) (v : G) : (run x).table v ≤ Fintype.card I := by
  rw [table_eq]
  exact (card_filter_le _ _).trans_eq card_univ

theorem ranked (x : I → G) :
    (run x).order.Nodup ∧
    (run x).order.Pairwise (fun a b => freq univ x b ≤ freq univ x a) ∧
    (run x).order.toFinset = univ.image x := by
  obtain ⟨nd,sorted,mem⟩ := collected (Fintype.card I) (run x).table (Fintype.card I)
  change (run x).order.Nodup at nd
  change (run x).order.Pairwise (fun a b => (run x).table b ≤ (run x).table a) at sorted
  change ∀ a, a ∈ (run x).order ↔ 0 < (run x).table a ∧ (run x).table a ≤ Fintype.card I at mem
  rw [table_eq] at sorted
  refine ⟨nd,sorted,?_⟩
  ext a
  rw [List.mem_toFinset, mem, and_iff_left (address x a), table_eq, freq_pos]

theorem length (x : I → G) : (run x).order.length = support x := by
  obtain ⟨nd,_,eq⟩ := ranked x
  rw [← List.toFinset_card_of_nodup nd, eq]
  rfl

theorem prefix_nd (x : I → G) (j : ℕ) : ((run x).order.take j).Nodup :=
  (List.nodup_append.mp ((List.take_append_drop j (run x).order).symm ▸ (ranked x).1)).1

/-- The first j entries form a top set, regardless of ties. -/
theorem top (x : I → G) {j : ℕ} (le : j ≤ support x) :
    Adaptive.Top (freq univ x) (univ.image x) ((run x).order.take j).toFinset j := by
  obtain ⟨_,sorted,eq⟩ := ranked x
  rw [← length x] at le
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [← eq, List.mem_toFinset]
    exact List.take_subset _ _ (List.mem_toFinset.mp ha)
  · rw [List.toFinset_card_of_nodup (prefix_nd x j), List.length_take_of_le le]
  · intro a ha b hb
    obtain ⟨all,out⟩ := mem_sdiff.mp hb
    rw [← eq, List.mem_toFinset] at all
    rw [List.mem_toFinset] at ha out
    rw [← List.take_append_drop j (run x).order] at sorted all
    exact (List.pairwise_append.mp sorted).2.2 a ha b ((List.mem_append.mp all).resolve_left out)

theorem s_eq (x : I → G) : (run x).s = support x := length x

/-- The scan uses the one sorted list for every trial index. Maximality
of its prefixes identifies the first successful test with J. -/
theorem j_eq (x : I → G) (pos : 0 < Fintype.card I) : (run x).j = J x := by
  change (advance (Fintype.card I) (run x).table (run x).order 0 0).value = J x
  rw [table_eq]
  apply eq_of_forall_ge_iff
  intro i
  by_cases lt : i < (run x).order.length
  · have t := top x (j:=i) (lt.le.trans_eq (length x))
    have test := advance_le (Fintype.card I) (freq univ x) (run x).order 0 0 i lt
    simp only [Nat.zero_add] at test
    rw [test, ← List.sum_toFinset _ (prefix_nd x i), Adaptive.least_iff pos]
    constructor
    · exact fun h => ⟨_,t.sub,t.size.le,h⟩
    · rintro ⟨U,sub,sz,mass⟩
      exact mass.trans (Nat.mul_le_mul_right _ (t.maximal sub sz))
  · have le := le_of_not_gt lt
    have cap := (advance_bounds (Fintype.card I) (freq univ x) (run x).order 0 0).2.1
    rw [Nat.zero_add] at cap
    exact iff_of_true (cap.trans le)
      ((Adaptive.at_most_support x pos).trans ((length x).symm.le.trans le))

/-- The cost bound uses the number of positive values, so it includes
both visits to empty buckets and traversal of every positive bucket. -/
theorem work (x : I → G) :
    (run x).work ≤ 13 + 14 * Fintype.card I + 10 * Fintype.card G + 14 * support x := by
  let n := Fintype.card I
  let f := tally x univ.toList
  let b := buckets n f.value univ.toList
  let r := collect b.value n
  let p := advance n f.value r.value 0 0
  have t : f.work = Fintype.card G + 7*n := by
    unfold f n
    rw [tally_work, length_toList, card_univ]
  have u : b.work = n + 1 + 7 * Fintype.card G := by
    unfold b
    rw [buckets_work, length_toList, card_univ]
  have v : r.work = 1 + 4*n + 4*r.value.length := collect_work _ _
  have z : p.work ≤ 1 + 8*r.value.length := (advance_bounds _ _ _ _ _).2.2
  have count : r.value.length = support x := length x
  change f.work + b.work + r.work + p.work + 2 * (n + Fintype.card G + r.value.length) + 10 ≤
    13 + 14 * n + 10 * Fintype.card G + 14 * support x
  omega

/-- On equal nonempty input and value domains, one linear pass for the
histogram, one bucket sort and one prefix scan suffice for both
statistics used by the adaptive selector. -/
theorem correct [Nonempty G] (x : I → G) (size : Fintype.card I = Fintype.card G) :
    (run x).j = Adaptive.J x ∧ (run x).s = Support.support x ∧
    (run x).work ≤ 64 * Fintype.card G := by
  have pos : 0 < Fintype.card G := Fintype.card_pos
  refine ⟨j_eq x (by omega), s_eq x, (work x).trans ?_⟩
  have small : support x ≤ Fintype.card G := card_le_univ _
  omega

end ModularGame.InputScan
