module

public import ModularGame.Reflection

@[expose] public section

/-!
# An exact cost for walking a reflected path

A trace lists the indices in the order of the backward destination lookups.
The last lookup finds an empty slot. Each earlier lookup reverses one edge.
-/
open Finset
noncomputable section
namespace ModularGame.Matching
variable {I G : Type*} [AddCommGroup G]
variable {M : Matching I G} {x : I → G} {h s t u v : G} {L : List I} {i j : I}

/-- Follow predecessors until there is no incoming arc. -/
inductive Trace (M : Matching I G) (x : I → G) (h : G) : G → List I → G → Prop
  | done {u : G} (stop : ∀ i ∈ M.used, M.head x h i ≠ u) : Trace M x h u [] u
  | step {i : I} (hi : i ∈ M.used) {L : List I} {u : G}
      (tail : Trace M x h (M.src i) L u) :
      Trace M x h (M.head x h i) (i :: L) u

theorem Trace.unique (ok : M.Valid x) (q : M.Trace x h s L u)
    {K : List I} (q' : M.Trace x h s K v) : K = L ∧ v = u := by
  induction q generalizing K with
  | @done u no =>
    cases q' with
    | done => exact ⟨rfl, rfl⟩
    | @step i hi => exact (no i hi rfl).elim
  | @step i hi _ _ _ ih =>
    generalize he : M.head x h i = z at q'
    cases q' with
    | done no => exact (no i hi he).elim
    | @step j hj _ _ tail =>
      have : i = j := ok.head_inj h hi hj he
      subst j
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

theorem Trace.stop (q : M.Trace x h s L u) : ∀ i ∈ M.used, M.head x h i ≠ u := by
  induction q with
  | done no => exact no
  | step _ _ ih => exact ih

theorem Walk.prepend {n : ℕ} (r : M.Walk x h s v n) (q : M.Trace x h v L u) :
    ∃ K, M.Trace x h s K u := by
  induction r generalizing L with
  | stop => exact ⟨L, q⟩
  | step hi _ ih => exact ih (.step hi q)

/-- Every backward search from a hole terminates. Choose the vertex of maximum
distance to the sink. An incoming arc there would increase the distance. -/
theorem trace_exists [Fintype G] (ok : M.Valid x) (hs : M.Free s) (h : G) :
    ∃ L u, M.Trace x h s L u := by
  classical
  let d (v : G) := if hv : M.Reaches x h s v then hv.choose else 0
  have hd (v : G) (hv : M.Reaches x h s v) : M.Walk x h s v (d v) := by
    simp only [d, dite_eq_left hv]
    exact hv.choose_spec
  let V := univ.filter (M.Reaches x h s)
  have vs : s ∈ V := mem_filter.mpr ⟨mem_univ _, reaches_self⟩
  obtain ⟨u, hu, hm⟩ := exists_max_image V d ⟨s, vs⟩
  have wu := hd u (mem_filter.mp hu).2
  have no : ∀ i ∈ M.used, M.head x h i ≠ u := by
    intro i hi he
    have wi : M.Walk x h s (M.src i) (d u + 1) := .step hi (he.symm ▸ wu)
    have ri : M.Reaches x h s (M.src i) := ⟨_, wi⟩
    have le := hm (M.src i) (mem_filter.mpr ⟨mem_univ _, ri⟩)
    have eq := (wi.unique ok hs hs (hd _ ri)).2
    omega
  obtain ⟨K, hK⟩ := wu.prepend (.done no)
  exact ⟨K, u, hK⟩

theorem Trace.depth {n : ℕ} (q : M.Trace x h v L u) (r : M.Walk x h s v n) :
    M.Walk x h s u (n + L.length) := by
  induction q generalizing n with
  | done => simpa using r
  | @step i hi _ _ _ ih =>
    have w := ih (Walk.step hi r)
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact w

theorem Trace.member_depth {n : ℕ} (q : M.Trace x h v L u) (r : M.Walk x h s v n)
    (hj : j ∈ L) : j ∈ M.used ∧ ∃ k > n, M.Walk x h s (M.src j) k := by
  induction q generalizing n with
  | done => simp at hj
  | @step i hi _ _ _ ih =>
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact ⟨hi, _, Nat.lt_succ_self _, .step hi r⟩
    · obtain ⟨hj, k, hk, hr⟩ := ih (Walk.step hi r) hj'
      exact ⟨hj, k, by omega, hr⟩

theorem Trace.nodup_aux (ok : M.Valid x) (hs : M.Free s)
    (q : M.Trace x h v L u) {n : ℕ} (r : M.Walk x h s v n) : L.Nodup := by
  induction q generalizing n with
  | done => simp
  | @step i hi _ _ tail ih =>
    have wi := Walk.step hi r
    refine List.nodup_cons.mpr ⟨?_, ih wi⟩
    intro hin
    obtain ⟨_, k, hk, wk⟩ := tail.member_depth wi hin
    exact hk.ne ((wi.unique ok hs hs wk).2)

theorem Trace.nodup (ok : M.Valid x) (hs : M.Free s) (q : M.Trace x h s L u) :
    L.Nodup := q.nodup_aux ok hs .stop

theorem Walk.zero (p : M.Walk x h s v 0) : v = s := by cases p; rfl

theorem Walk.last {n : ℕ} (r : M.Walk x h s v (n+1)) :
    ∃ j ∈ M.used, M.head x h j = s ∧ M.Walk x h (M.src j) v n := by
  induction n generalizing v with
  | zero =>
    cases r with
    | @step j hj _ rest =>
      have e : M.head x h j = s := rest.zero
      exact ⟨j, hj, e, .stop⟩
  | succ n ih =>
    cases r with
    | step hi rest =>
      obtain ⟨j, hj, e, r'⟩ := ih rest
      exact ⟨j, hj, e, .step hi r'⟩

theorem Trace.covers (ok : M.Valid x) (hi : i ∈ M.used)
    (q : M.Trace x h v L u) {n : ℕ} (r : M.Walk x h v (M.src i) (n+1)) :
    i ∈ L := by
  induction q generalizing n with
  | done no =>
    obtain ⟨j, hj, e, _⟩ := r.last
    exact (no j hj e).elim
  | @step j hj _ _ _ ih =>
    obtain ⟨k, hk, e, p⟩ := r.last
    have : k = j := ok.head_inj h hk hj e
    subst k
    cases n with
    | zero =>
      have e' : M.src i = M.src j := p.zero
      exact List.mem_cons.mpr (.inl (ok.left hi hj e'))
    | succ n => exact List.mem_cons.mpr (.inr (ih p))

theorem Trace.toFinset_eq [DecidableEq I] (ok : M.Valid x) (hs : M.Free s)
    (q : M.Trace x h s L u) : L.toFinset = M.path x h s := by
  ext j
  rw [List.mem_toFinset, mem_path]
  constructor
  · intro hj
    obtain ⟨hj, n, _, p⟩ := q.member_depth .stop hj
    exact ⟨hj, _, p⟩
  · rintro ⟨hj, n, p⟩
    obtain ⟨k, rfl, _⟩ := p.from_src ok hs hj
    exact q.covers ok hj p

/-- Exact number of successful lookups, excluding the final empty lookup. -/
theorem Trace.length_eq (ok : M.Valid x) (hs : M.Free s) (q : M.Trace x h s L u) :
    L.length = (M.path x h s).card := by
  classical
  rw [← q.toFinset_eq ok hs, List.toFinset_card_of_nodup (q.nodup ok hs)]

end ModularGame.Matching
