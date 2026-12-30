import ModularGame.Blocking.Phase

/-!
# Forward construction of the BFS frontiers

The clipped shortest-distance labels used in the phase proofs can
be obtained by iterative expansion from the source. Stop at the
first sink frontier or at depth 20C. Scanned slots are disjoint
from all earlier scans, and on success the resulting table suffices
to construct exactly the charged level graph.
-/
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Blocking
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f : Arc G → ℕ} {k i : ℕ}

namespace Data

def front (N : Data G) (f : Arc G → ℕ) (i : ℕ) :=
  univ.filter (fun v => N.label f v=i)

def seen (N : Data G) (f : Arc G → ℕ) (i : ℕ) :=
  univ.filter (fun v => N.label f v ≤ i)

def slots (N : Data G) (X : Finset (Vertex G)) :=
  (N.table univ).filter (fun a => N.stored a ∧ N.fromV a ∈ X)

def reveal (N : Data G) (f : Arc G → ℕ) (X S : Finset (Vertex G)) :=
  ((N.slots X).filter (N.residual f)).image N.toV \ S

def history (N : Data G) (f : Arc G → ℕ) (i : ℕ) :=
  univ.filter (fun a => N.stored a ∧ N.label f (N.fromV a) < i)

def cutoff (N : Data G) (f : Arc G → ℕ) := min (N.distance f) N.horizon

@[simp] theorem front_in {v : Vertex G} : v ∈ N.front f i ↔ N.label f v=i := by simp [front]
@[simp] theorem seen_in {v : Vertex G} : v ∈ N.seen f i ↔ N.label f v ≤ i := by simp [seen]
@[simp] theorem history_in {a : Dart G} :
    a ∈ N.history f i ↔ N.stored a ∧ N.label f (N.fromV a) < i := by simp [history]

theorem start (N : Data G) (f : Arc G → ℕ) : N.front f 0={source} := by
  ext v
  rw [front_in,mem_singleton]
  constructor
  · intro eq
    have reach : Reach N (N.residual f) (N.label f v) v :=
      reach_near (eq.le.trans (Nat.zero_le _))
    rw [eq] at reach
    cases reach
    rfl
  rintro rfl
  exact (near_dual N _).1

theorem seen_succ (N : Data G) (f : Arc G → ℕ) (i : ℕ) :
    N.seen f (i+1) = N.seen f i ∪ N.front f (i+1) := by
  ext v
  simp only [seen_in,mem_union,front_in]
  omega

end Data
open Data

theorem Sound.slot (h : Sound N k f) {a : Dart G} (used : N.stored a)
    (expanded : N.expanded f (N.fromV a)) : a ∈ N.table univ := by
  have mem := h.local_table (show a ∈ N.explored f from
    mem_filter.mpr ⟨mem_univ _,used,expanded⟩)
  rcases mem_union.mp mem with root|fan
  · exact mem_union_left _ root
  obtain ⟨q,_,hit⟩ := mem_biUnion.mp fan
  exact Data.table_fan (mem_univ q) hit

theorem Sound.outgoing (h : Sound N k f) (before : i < N.distance f)
    {a : Dart G} : a ∈ N.slots (N.front f i) ↔
      N.stored a ∧ N.label f (N.fromV a)=i := by
  unfold slots
  rw [mem_filter,front_in]
  exact ⟨And.right,fun x => ⟨h.slot x.1 (x.2.trans_lt before),x⟩⟩

theorem Sound.frontier (h : Sound N k f) (before : i < N.cutoff f) :
    N.front f (i+1)=N.reveal f (N.front f i) (N.seen f i) := by
  have d : i < N.distance f := before.trans_le (min_le_left _ _)
  have short : i+1 ≤ N.horizon := before.trans_le (min_le_right _ _)
  ext v
  rw [front_in,reveal,mem_sdiff,seen_in]
  constructor
  · intro hv
    have ne : v ≠ source := by
      rintro rfl
      have z : N.label f source = 0 := (near_dual N _).1
      omega
    obtain ⟨a,ok,tight,rfl⟩ := predecessor (N:=N) (R:=N.residual f) (hv.le.trans short) ne
    change N.label f (N.toV a)=N.label f (N.fromV a)+1 at tight
    exact ⟨mem_image.mpr ⟨a,mem_filter.mpr ⟨(h.outgoing d).mpr ⟨h.store ok,by omega⟩,ok⟩,rfl⟩,
      by omega⟩
  rintro ⟨mem,late⟩
  obtain ⟨a,hit,rfl⟩ := mem_image.mp mem
  obtain ⟨part,ok⟩ := mem_filter.mp hit
  have rank := ((h.outgoing d).mp part).2
  have high : N.label f (N.toV a) ≤ N.label f (N.fromV a)+1 :=
    (near_dual N _).2 a ok
  omega

theorem Sound.next_scan (h : Sound N k f) (before : i < N.distance f) :
    N.history f (i+1) = N.history f i ∪ N.slots (N.front f i) ∧
    Disjoint (N.history f i) (N.slots (N.front f i)) := by
  constructor
  · ext a
    rw [history_in,mem_union,history_in,h.outgoing before]
    by_cases ok : N.stored a <;> simp only [ok,true_and,false_and] <;> first | omega | simp
  rw [disjoint_left]
  intro a old new
  exact ((history_in.mp old).2.ne ((h.outgoing before).mp new).2).elim

inductive Scan (N : Data G) (f : Arc G → ℕ) :
    ℕ → Finset (Vertex G) → Finset (Vertex G) → Finset (Dart G) → ℕ → Prop
  | start : Scan N f 0 {source} {source} ∅ 0
  | advance {i c : ℕ} {S X : Finset (Vertex G)} {E : Finset (Dart G)}
      (prev : Scan N f i S X E c) (short : i < N.horizon) (openSink : sink ∉ S) :
      Scan N f (i+1) (S ∪ N.reveal f X S) (N.reveal f X S)
        (E ∪ ((N.slots X).filter (fun a => N.toV a ∈ N.reveal f X S)))
        (c+(N.slots X).card)

def Data.graphAt (N : Data G) (f : Arc G → ℕ) (i : ℕ) :=
  (N.history f i).filter (Tight N (N.label f))

theorem Sound.graph_step (h : Sound N k f) (before : i < N.distance f) :
    N.graphAt f (i+1) = N.graphAt f i ∪
      ((N.slots (N.front f i)).filter (fun a => N.toV a ∈ N.front f (i+1))) := by
  rw [graphAt,graphAt,(h.next_scan before).1,filter_union]
  congr 1
  apply filter_congr
  intro a ha
  have rank := ((h.outgoing before).mp ha).2
  rw [front_in,Tight,rank]

theorem Sound.scan (h : Sound N k f) (time : i ≤ N.cutoff f) :
    Scan N f i (N.seen f i) (N.front f i) (N.graphAt f i) (N.history f i).card := by
  induction i with
  | zero =>
    have root : N.seen f 0={source} := by
      rw [← N.start f]
      ext v
      simp
    rw [root,N.start,graphAt,show N.history f 0=∅ by ext; simp,filter_empty,card_empty]
    exact .start
  | succ i ih =>
    have short : i < N.horizon := time.trans (min_le_right _ _)
    have before : i < N.distance f := time.trans (min_le_left _ _)
    have active : sink ∉ N.seen f i := by
      rw [seen_in]
      exact Nat.not_le.mpr before
    have next := (ih (Nat.le_of_succ_le time)).advance short active
    rw [N.seen_succ,h.graph_step before,h.frontier time,(h.next_scan before).1,
      card_union_of_disjoint (h.next_scan before).2]
    exact next

theorem Sound.bfs (h : Sound N k f) :
    ∃ S X E b, Scan N f (N.cutoff f) S X E b ∧
      b ≤ (N.explored f).card ∧ b ≤ N.phaseCap ∧
      (N.distance f ≤ N.horizon → sink ∈ X ∧ E=N.levelGraph f ∧ b=(N.explored f).card) ∧
      (N.horizon < N.distance f → sink ∉ S) := by
  have sub : N.history f (N.cutoff f) ⊆ N.explored f := by
    intro a ha
    obtain ⟨store,dist⟩ := history_in.mp ha
    exact mem_filter.mpr ⟨mem_univ _,store,dist.trans_le (min_le_left _ _)⟩
  refine ⟨_,_,_,_,h.scan (le_refl _),card_le_card sub,(card_le_card sub).trans h.local_bound,?_,?_⟩
  · intro short
    rw [cutoff,min_eq_left short]
    have eq : N.history f (N.distance f)=N.explored f := by
      ext a
      rw [history_in]
      exact ⟨fun x => mem_filter.mpr ⟨mem_univ _,x⟩,fun x => (mem_filter.mp x).2⟩
    rw [graphAt,eq]
    exact ⟨front_in.mpr rfl,rfl,rfl⟩
  intro far
  rw [cutoff,min_eq_right far.le,seen_in]
  exact Nat.not_le.mpr far

end ModularGame.Blocking
