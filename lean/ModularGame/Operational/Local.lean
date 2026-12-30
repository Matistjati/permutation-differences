import ModularGame.Operational.Sweep
import ModularGame.Operational.Charges

/-!
# Local implementation of the terminal scan

It suffices to enumerate possible partners and to compare each candidate
with previously accepted candidates. We count one check for each ordered
comparison, including those after the first conflict. The test only needs
the two candidate records and the chosen shift.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Endpoints Long Virtual

variable {G : Type*} [DecidableEq G] {A E H : Finset G} {C : Finset (G×G)}

def inspect (test : G → G → Bool) : List G → Finset G × ℕ
  | [] => (∅,0)
  | a :: xs =>
    let (S,c) := inspect test xs
    (if ∃ b ∈ S, test a b = true then S else insert a S, c+S.card)

theorem inspect_eq (test : G → G → Bool) {xs : List G} (nd : xs.Nodup)
    (sub : xs.toFinset ⊆ A)
    (eq : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (test a b = true ↔ (a,b) ∈ C)) :
    (inspect test xs).1 = greedy C xs ∧ (inspect test xs).2 ≤ xs.length^2 := by
  induction xs with
  | nil => simp [inspect,greedy]
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at sub
    have ha := sub (mem_insert_self _ _)
    have rest := (subset_insert a xs.toFinset).trans sub
    obtain ⟨ih₁,ih₂⟩ := ih tail rest
    have good := (greedy_scan C tail).sub
    have hits : (∃ b ∈ greedy C xs, test a b = true) ↔ ∃ b ∈ greedy C xs, (a,b) ∈ C := by
      refine exists_congr fun b => and_congr_right fun hb => eq _ ha _ (rest (good hb)) ?_
      rintro rfl
      exact fresh (List.mem_toFinset.mp (good hb))
    have cap := (card_le_card good).trans_eq (List.toFinset_card_of_nodup tail)
    simp only [inspect,greedy,ih₁,hits,List.length_cons]
    exact ⟨trivial,by nlinarith⟩

variable [AddCommGroup G] {L : G → Finset G} {k a b : G}

theorem partners (E H : Finset G) (L : G → Finset G) (k : G) :
    Marks.remain E H L k =
      (H.image (fun u => k-u)).filter (fun a => a ∈ E ∧ k-a ∉ L a) := by
  ext a
  rw [Marks.mem_remain,mem_filter,mem_image]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨⟨k-a,hb,sub_sub_cancel _ _⟩,ha,hc⟩
  rintro ⟨⟨q,hq,rfl⟩,ha,hc⟩
  exact ⟨ha,by simpa only [sub_sub_cancel] using hq,hc⟩

theorem graph_pair (ha : a ∈ Marks.remain E H L k) (hb : b ∈ Marks.remain E H L k) :
    (a,b) ∈ Marks.graph E H L C k ↔ (a,b) ∈ C ∨ k-b ∈ L a ∨ k-a ∈ L b := by
  have ea := (mem_sdiff.mp ha).1
  have eb := (mem_sdiff.mp hb).1
  have swap : (a,b) ∈ (Marks.clash E H L k).image Prod.swap ↔
      (b,a) ∈ Marks.clash E H L k := by
    constructor
    · intro h
      obtain ⟨p,hp,e⟩ := mem_image.mp h
      have q : p = (b,a) := by simpa using congrArg Prod.swap e
      exact q ▸ hp
    intro h
    exact mem_image.mpr ⟨(b,a),h,rfl⟩
  rw [Marks.graph,mem_union,mem_union,swap]
  simp only [Marks.clash,mem_filter,mem_product,ea,eb,
    and_self,true_and,or_assoc]

def testPartner (test : G → G → Bool) (L : G → Finset G) (k a b : G) : Bool :=
  test a b || decide (k-b ∈ L a) || decide (k-a ∈ L b)

theorem local_scan (test : G → G → Bool)
    (eq : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (test a b = true ↔ (a,b) ∈ C))
    (π : Equiv.Perm ↥(Marks.remain E H L k)) :
    let S := inspect (testPartner test L k) (sequence π (positions _))
    S.1 = takeAll (Marks.graph E H L C k) π ∧ S.2 ≤ H.card^2 := by
  intro S
  let R := Marks.remain E H L k
  have sub : (sequence π (positions R)).toFinset ⊆ R := (sequence_full π).le
  have cap : R.card ≤ H.card := by
    rw [show R = _ from partners E H L k]
    exact (card_filter_le _ _).trans card_image_le
  have total : (sequence π (positions R)).length = R.card := by
    simp [sequence,positions]
  refine And.imp_right (fun bound => bound.trans (Nat.pow_le_pow_left (total.le.trans cap) 2))
    (inspect_eq _ (sequence_ok π (nodup_toList _)) sub ?_)
  intro a ha b hb ne
  simp only [graph_pair ha hb,testPartner,Bool.or_eq_true,decide_eq_true_eq,
    eq _ (Marks.mem_remain.mp ha).1 _ (Marks.mem_remain.mp hb).1 ne,or_assoc]

variable {I J V : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq V]
  [Fintype J] [Fintype G]

omit [AddCommGroup G] [Fintype G] in
theorem short_test (M : Matching I G) (p : G → Offer I G) :
    ∀ a ∈ E, ∀ b ∈ E, a ≠ b →
      (decide (¬ Disjoint ((p a).resources M) ((p b).resources M)) = true ↔
      (a,b) ∈ conflicts M p E) := by
  intro a ha b hb _
  simp [conflicts,ha,hb]

omit [AddCommGroup G] in
theorem long_test {r : G → J} {f : J → G} (rep : ∀ a ∈ E, f (r a) = a)
    (tags : J → Finset V) (seen : J → Finset G) :
    ∀ a ∈ E, ∀ b ∈ E, a ≠ b →
      (decide (¬ Disjoint (seen (r a)) (seen (r b)) ∨ ¬ Disjoint (tags (r a)) (tags (r b))) =
        true ↔ (a,b) ∈ sharing E r tags (Long.clash seen)) := by
  intro a ha b hb ne
  have diff : r a ≠ r b := fun h => ne (Append.rep_inj rep ha hb h)
  have old : (r a,r b) ∈ Long.clash seen ↔ ¬ Disjoint (seen (r a)) (seen (r b)) := by
    constructor
    · intro h clear
      obtain ⟨w,_,hit⟩ := mem_biUnion.mp h
      obtain ⟨u,v,_⟩ := mem_offDiag.mp hit
      exact disjoint_left.mp clear (mem_filter.mp u).2 (mem_filter.mp v).2
    exact fun h => Classical.byContradiction (fun bad => h (clash_disjoint diff bad))
  simp [sharing,Append.extra,mem_offDiag,ha,hb,ne,old]

/- Even reserving 64L elementary slots per pair and the full
worst-case Dinitz budget fits inside the additional allowance. -/
omit [DecidableEq G] [AddCommGroup G] in
theorem local_allowance {a w q c : ℕ} (R : Blocking.Data G)
    (s : Scale.Setting (Fintype.card G) H.card a w 1 q)
    (few : R.D.card ≤ w) (short : R.C ≤ q) (checks : c ≤ H.card^2) :
    R.budget + 64*(c*q) ≤ Long.allowance (Fintype.card G) R.F q w := by
  have sq : (R.D.card+2)^2 ≤ 4*(w+1)^2 := by
    have le := Nat.pow_le_pow_left (show R.D.card+2 ≤ 2*(w+1) by omega) 2
    simpa [mul_pow] using le
  have le := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left R.F short)
    (Fintype.card G)) sq
  have base : Fintype.card G ≤ (Fintype.card G+R.F*q)*(w+1)^2 :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold Blocking.Data.budget Blocking.Data.factor Long.allowance
  linarith only [le,base,(Nat.mul_le_mul_right q checks).trans s.small,
    Nat.zero_le ((Fintype.card G+R.F*q)*(w+1)^2)]

end ModularGame.Operational
