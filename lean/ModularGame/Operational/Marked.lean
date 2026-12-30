import ModularGame.Operational.Local
import ModularGame.Operational.Partial.Sweep
import ModularGame.Operational.Partial.Payment
import ModularGame.Support.Joint

/-!
# The early greedy scan by marking resources

A pass uses three banks of bits, for exclusive resources, selected
partners, and holes marked by selected records. A check probes one bit
and setting one bit counts as a write even if it is already set.
Every query is scanned to its end, including on rejected records.
These are counts of accesses to the marking sets. The permutation and
the packet representatives are inputs, as in the verification of the
other scans.
-/
open Finset
noncomputable section
namespace ModularGame.Operational.Marked
open Samples Virtual

variable {G T : Type*} [DecidableEq G] [DecidableEq T]

def probe (B : Finset T) : List T → Bool × ℕ
  | [] => (false,0)
  | a :: xs =>
    let r := probe B xs
    (r.1 || decide (a ∈ B), r.2+1)

def stamp (B : Finset T) : List T → Finset T × ℕ
  | [] => (B,0)
  | a :: xs =>
    let r := stamp B xs
    (insert a r.1,r.2+1)

theorem probes (B : Finset T) (xs : List T) :
    ((probe B xs).1 = true ↔ ¬ Disjoint xs.toFinset B) ∧ (probe B xs).2 = xs.length := by
  induction xs with
  | nil => simp [probe]
  | cons a xs ih =>
    simp only [probe,Bool.or_eq_true,ih.1,decide_eq_true_eq,List.toFinset_cons,
      disjoint_insert_left,ih.2,List.length_cons]
    tauto

theorem stamps (B : Finset T) (xs : List T) :
    stamp B xs = (xs.toFinset ∪ B,xs.length) := by
  induction xs with
  | nil => simp [stamp]
  | cons a xs ih => simp [stamp,ih,insert_union]

structure State (G T : Type*) where
  kept : Finset G
  bits : Finset T
  checks : ℕ
  writes : ℕ

/-- The order from the library is reversed, so the tail runs first. -/
def pass (query mark : G → Finset T) : List G → State G T
  | [] => ⟨∅,∅,0,0⟩
  | a :: xs =>
    let s := pass query mark xs
    let r := probe s.bits (query a).toList
    if r.1 = true then ⟨s.kept,s.bits,s.checks+r.2,s.writes⟩
    else
      let q := stamp s.bits (mark a).toList
      ⟨insert a s.kept,q.1,s.checks+r.2,s.writes+q.2⟩

variable {C : Finset (G×G)} {A : Finset G} {query mark : G → Finset T}

theorem correct (edges : ∀ a ∈ A, ∀ b ∈ A,
    (a,b) ∈ C ↔ ¬ Disjoint (query a) (mark b))
    {xs : List G} (nd : xs.Nodup) (sub : xs.toFinset ⊆ A) :
    pass query mark xs =
      ⟨greedy C xs, (greedy C xs).biUnion mark,
       ∑ a ∈ xs.toFinset, (query a).card, ∑ a ∈ greedy C xs, (mark a).card⟩ := by
  induction xs with
  | nil => simp [pass,greedy]
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at sub
    have old := (subset_insert a xs.toFinset).trans sub
    have ha := sub (mem_insert_self _ _)
    have kept := (greedy_scan C tail).sub
    have out : a ∉ xs.toFinset := by simpa
    have new : a ∉ greedy C xs := fun h => out (kept h)
    have hit : (probe ((greedy C xs).biUnion mark) (query a).toList).1 = true ↔
        ∃ b ∈ greedy C xs, (a,b) ∈ C := by
      rw [(probes _ _).1,toList_toFinset,not_disjoint_iff]
      constructor
      · rintro ⟨t,ht,mem⟩
        obtain ⟨b,hb,h⟩ := mem_biUnion.mp mem
        exact ⟨b,hb,(edges _ ha _ (old (kept hb))).2 (not_disjoint_iff.mpr ⟨t,ht,h⟩)⟩
      rintro ⟨b,hb,h⟩
      obtain ⟨t,ht,v⟩ := not_disjoint_iff.mp ((edges _ ha _ (old (kept hb))).1 h)
      exact ⟨t,ht,mem_biUnion.mpr ⟨b,hb,v⟩⟩
    rw [pass,ih tail old,greedy,List.toFinset_cons,sum_insert out]
    simp only [hit, (probes _ _).2, length_toList,stamps,toList_toFinset]
    split <;> simp [new,add_comm]

theorem apart {α β : Type*} {r s : Finset α} {p q : Finset β} :
    Disjoint (r.disjSum p) (s.disjSum q) ↔ Disjoint r s ∧ Disjoint p q := by
  constructor
  · intro h
    exact ⟨disjoint_left.mpr (fun _ x y => disjoint_left.mp h
      (inl_mem_disjSum.mpr x) (inl_mem_disjSum.mpr y)),
      disjoint_left.mpr (fun _ x y => disjoint_left.mp h
      (inr_mem_disjSum.mpr x) (inr_mem_disjSum.mpr y))⟩
  rintro ⟨l,r⟩
  apply disjoint_left.mpr
  rintro (a|b) x y
  · exact disjoint_left.mp l (inl_mem_disjSum.mp x) (inl_mem_disjSum.mp y)
  exact disjoint_left.mp r (inr_mem_disjSum.mp x) (inr_mem_disjSum.mp y)

variable [AddCommGroup G] {E H : Finset G} {R : G → Finset T}
  {L : G → Finset G} {k a b : G}

/-- Query the exclusive resources, selected partners in the record's
mark list, and whether the record's partner was already marked. -/
def asks (R : G → Finset T) (L : G → Finset G) (k a : G) :=
  (R a).disjSum ((L a).disjSum {k-a})

def sets (R : G → Finset T) (L : G → Finset G) (k a : G) :=
  (R a).disjSum (({k-a} : Finset G).disjSum (L a))

def width (R : G → Finset T) (L : G → Finset G) (a : G) :=
  (R a).card + (L a).card + 1

omit [DecidableEq T] in
theorem pair (edges : ∀ a ∈ E, ∀ b ∈ E, (a,b) ∈ C ↔ ¬ Disjoint (R a) (R b))
    (ha : a ∈ Marks.remain E H L k) (hb : b ∈ Marks.remain E H L k) :
    (a,b) ∈ Marks.graph E H L C k ↔ ¬ Disjoint (asks R L k a) (sets R L k b) := by
  rw [graph_pair ha hb,edges _ (Marks.mem_remain.mp ha).1 _ (Marks.mem_remain.mp hb).1,
    asks,sets,apart,apart,disjoint_singleton_left,disjoint_singleton_right]
  tauto

def selected (R : G → Finset T) (π : Equiv.Perm ↥(Marks.remain E H L k)) :=
  pass (asks R L k) (sets R L k) (sequence π (positions _))

theorem sweep_eq (edges : ∀ a ∈ E, ∀ b ∈ E, (a,b) ∈ C ↔ ¬ Disjoint (R a) (R b))
    (π : Equiv.Perm ↥(Marks.remain E H L k)) :
    let S := takeAll (Marks.graph E H L C k) π
    selected R π =
      ⟨S, S.biUnion (sets R L k), ∑ a ∈ Marks.remain E H L k, width R L a,
        ∑ a ∈ S, width R L a⟩ := by
  intro S
  have cmp := correct (A:=Marks.remain E H L k) (fun _ ha _ hb => pair edges ha hb)
    (sequence_ok π (xs:=positions _) (nodup_toList _)) (sequence_full π).le
  have qa (a : G) : (asks R L k a).card = width R L a := by
    simp [asks,width,add_assoc]
  have ma (a : G) : (sets R L k a).card = width R L a := by
    simp [sets,width,add_assoc,add_comm,add_left_comm]
  simpa only [selected,S,takeAll,qa,ma,sequence_full π] using cmp

/-- Determine all eligible records. Each record costs one hole lookup,
then one comparison for each of its marks. -/
def filterPass (H : Finset G) (L : G → Finset G) (k : G) : List G → Finset G × ℕ
  | [] => (∅,0)
  | a :: xs =>
    let r := filterPass H L k xs
    let q := probe {k-a} (L a).toList
    (if k-a ∈ H ∧ q.1 ≠ true then insert a r.1 else r.1, r.2+1+q.2)

theorem filtered {xs : List G} (nd : xs.Nodup) (H : Finset G) (L : G → Finset G) (k : G) :
    filterPass H L k xs =
      (xs.toFinset.filter (fun a => k-a ∈ H ∧ k-a ∉ L a),
        ∑ a ∈ xs.toFinset, (1+(L a).card)) := by
  induction xs with
  | nil => simp [filterPass]
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have out : a ∉ xs.toFinset := by simpa
    rw [filterPass,ih tail,List.toFinset_cons,sum_insert out,filter_insert]
    simp only [ne_eq,(probes _ _).1,toList_toFinset,disjoint_singleton_right,
      (probes _ _).2,length_toList,not_not]
    congr 1
    omega

theorem eligible (E H : Finset G) (L : G → Finset G) (k : G) :
    filterPass H L k E.toList =
      (Marks.remain E H L k,∑ a ∈ E, (1+(L a).card)) := by
  rw [filtered (nodup_toList E),toList_toFinset]
  congr 1
  ext
  rw [mem_filter,Marks.mem_remain]

theorem same (edges : ∀ a ∈ E, ∀ b ∈ E, (a,b) ∈ C ↔ ¬ Disjoint (R a) (R b))
    (π : Equiv.Perm ↥(Marks.remain E H L k)) :
    (selected R π).kept = takeAll (Marks.graph E H L C k) π := by
  rw [sweep_eq edges]

theorem valid (edges : ∀ a ∈ E, ∀ b ∈ E, (a,b) ∈ C ↔ ¬ Disjoint (R a) (R b))
    (π : Equiv.Perm ↥(Marks.remain E H L k)) :
    Endpoints.Scan (Marks.graph E H L C k) (Marks.remain E H L k) (selected R π).kept := by
  rw [same edges]
  exact takeAll_scan _ _

/-- Every continuation gets exactly the same selected family, for
each choice of the shift and permutation. This includes the early
walk continuation that caps the family and runs the reflections. -/
theorem law {B : Type*} {good : B → Prop}
    (edges : ∀ a ∈ E, ∀ b ∈ E, (a,b) ∈ C ↔ ¬ Disjoint (R a) (R b))
    (act : Action E H L C good) (k : G) :
    order act k = Long.Spin.draw (fun π : Equiv.Perm ↥(Marks.remain E H L k) =>
      act k _ (valid edges π)) := by
  have cmp (A B : Finset G)
      (u : Endpoints.Scan (Marks.graph E H L C k) (Marks.remain E H L k) A)
      (v : Endpoints.Scan (Marks.graph E H L C k) (Marks.remain E H L k) B)
      (e : B = A) : act k A u = act k B v := by subst B; rfl
  unfold order
  apply congrArg Long.Spin.draw
  funext π
  exact cmp _ _ _ _ (same edges π)

def cost (R : G → Finset T) (π : Equiv.Perm ↥(Marks.remain E H L k)) :=
  (filterPass H L k E.toList).2 + (selected R π).checks + (selected R π).writes

theorem cost_eq (edges : ∀ a ∈ E, ∀ b ∈ E, (a,b) ∈ C ↔ ¬ Disjoint (R a) (R b))
    (π : Equiv.Perm ↥(Marks.remain E H L k)) :
    cost R π =
      (∑ a ∈ E, (1+(L a).card)) +
      (∑ a ∈ Marks.remain E H L k, width R L a) +
      (∑ a ∈ takeAll (Marks.graph E H L C k) π, width R L a) := by
  rw [cost,eligible,sweep_eq edges]

theorem linear {j : ℕ} (edges : ∀ a ∈ E, ∀ b ∈ E,
    (a,b) ∈ C ↔ ¬ Disjoint (R a) (R b))
    (short : ∀ a ∈ E, (R a).card ≤ 2*(j+1) ∧ (L a).card ≤ j+1)
    (π : Equiv.Perm ↥(Marks.remain E H L k)) :
    cost R π ≤ 10*(E.card*(j+1)) := by
  rw [cost_eq edges]
  have sub : Marks.remain E H L k ⊆ E := fun _ h => (Marks.mem_remain.mp h).1
  have bound (A : Finset G) (inside : A ⊆ E) :
      ∑ a ∈ A, width R L a ≤ E.card*(4*(j+1)) := by
    refine le_trans (sum_le_card_nsmul _ _ _ ?_)
      (show A.card • (4*(j+1)) ≤ E.card*(4*(j+1)) from
        by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card inside))
    intro a ha
    obtain ⟨x,y⟩ := short a (inside ha)
    unfold width
    omega
  have gate : ∑ a ∈ E, (1+(L a).card) ≤ E.card*(2*(j+1)) := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun a ha => by have := (short a ha).2; omega)
  apply (Nat.add_le_add (Nat.add_le_add gate (bound _ sub))
    (bound _ ((takeAll_scan _ π).sub.trans sub))).trans
  exact le_of_eq (by ring)

variable {I : Type*} [DecidableEq I] [Fintype G]
  {M B : Matching I G} {x : I → G} {X : Finset I}
  {j w Q : ℕ} {h : G} {p : G → Offer I G}

abbrev resources (M : Matching I G) (p : G → Offer I G) (a : G) :=
  (p a).resources M

omit [Fintype G] [AddCommGroup G] in
theorem offers (M : Matching I G) (p : G → Offer I G) (E : Finset G) :
    ∀ a ∈ E, ∀ b ∈ E, (a,b) ∈ conflicts M p E ↔
      ¬ Disjoint (resources M p a) (resources M p b) := by
  intro a ha b hb
  simp [conflicts,ha,hb,resources]

theorem packets (ok : M.Valid x) (policy : Policy x X Q j) (h : G)
    (z : Experiment M x X Q j)
    (π : Equiv.Perm ↥(Marks.remain (surviving (policy.complete M) (values x X) h z)
      M.holes (markedHoles M x h (policy.propose M h z)) k)) :
    let E := surviving (policy.complete M) (values x X) h z
    let p := policy.propose M h z
    (selected (resources M p) π).kept =
      takeAll (Marks.graph E M.holes (markedHoles M x h p) (conflicts M p E) k) π ∧
    cost (resources M p) π ≤ 10*(M.holes.card*Q*(j+1)) := by
  intro E p
  refine ⟨same (offers M p E) π,?_⟩
  apply (linear (j:=j) (offers M p E) _ π).trans
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (surviving_size ok h z (policy.complete M)))
  intro a ha
  have ep : 0 < E.card := card_pos.mpr ⟨a,ha⟩
  have depth : (p a).steps.length+1 ≤ j+1 :=
    Nat.succ_le_succ ((policy.selected M ok h z ep).choose_spec.chosen a ha).2.2.1
  exact ⟨(resources_size M (p a)).trans (Nat.mul_le_mul_left 2 depth),
    (marks_card ok h _).trans (((p a).sites_size M).trans depth)⟩

/-- The nonempty branch of the exact scan shared by the partial and
dense-support stages. The two draws are unchanged. Only the way the
continuation's set is computed changes. -/
theorem early (ok : M.Valid x) (le : j ≤ M.holes.card) (dis : Disjoint M.used X)
    (mp : 0 < M.holes.card) (policy : Policy x X Q (Scale.time w))
    (h : G) (z : Experiment M x X Q (Scale.time w))
    (ep : 0 < (surviving (policy.complete M) (values x X) h z).card) :
    Early.scan ok le dis mp policy h z =
      let E := surviving (policy.complete M) (values x X) h z
      let p := policy.propose M h z
      let sel := (policy.selected M ok h z ep).choose_spec
      let act := Early.act ok le dis (E:=E) (h:=h) (p:=p)
        (fun a ha => (sel.chosen a ha).2.1) w Q
      haveI : Nonempty ↥(E ×ˢ M.holes) :=
        (card_pos.mp (by rw [card_product]; exact Nat.mul_pos ep mp)).to_subtype
      Long.Spin.draw (fun q : ↥(E ×ˢ M.holes) =>
        Long.Spin.draw (fun π : Equiv.Perm ↥(Marks.remain E M.holes
            (markedHoles M x h p) (q.val.1+q.val.2)) =>
          act _ _ (valid (offers M p E) π))) := by
  have : Nonempty ↥(surviving (policy.complete M) (values x X) h z ×ˢ M.holes) :=
    (card_pos.mp (by rw [card_product]; exact Nat.mul_pos ep mp)).to_subtype
  unfold Early.scan
  dsimp only
  rw [Long.Spin.test,dite_eq_left ep,sweep]
  apply congrArg Long.Spin.draw
  funext q
  exact law (offers _ _ _) _ _

/-- The packet term of the original walk charge already covers
one tenth of all the marking accesses. This holds pointwise on the
prepared state M, including for unsuccessful scans. B is the state
before the random reversals. -/
theorem price (ok : M.Valid x) (count : M.holes.card = B.holes.card)
    (policy : Policy x X Q (Scale.time w)) (h : G)
    (z : Experiment M x X Q (Scale.time w))
    (π : Equiv.Perm ↥(Marks.remain (surviving (policy.complete M) (values x X) h z)
      M.holes (markedHoles M x h (policy.propose M h z)) k)) :
    Support.work x w Q B X + (cost (resources M (policy.propose M h z)) π : ℝ)
      ≤ 11 * Support.work x w Q B X := by
  have nn (t : ℕ) (N : Matching I G) : 0 ≤ Mixing.cost x t N := by
    induction t generalizing N with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Mixing.cost]
      exact div_nonneg (sum_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) (ih _))
        (Nat.cast_nonneg _)
  have bound := (packets ok policy h z π).2
  rw [count] at bound
  have spend : (cost (resources M (policy.propose M h z)) π : ℝ) ≤
      10*((B.holes.card*Q*(Scale.time w+1):ℕ):ℝ) := by exact_mod_cast bound
  unfold Support.work Samples.charge
  linarith only [spend,nn (Few.steps B.holes.card w) B,Nat.cast_nonneg (α:=ℝ) (Fintype.card G)]

end ModularGame.Operational.Marked
