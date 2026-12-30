import ModularGame.Reserve.Output

/-!
# Recursive answers and their continuation

For the uniform charge bound we use a return policy defined on all
correct answers. An output trace records one such answer per call,
the assignment to the parent cosets, the final insertions, and the
actual output of correction.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {S : Finset G}
  {T w Λ L M F : ℕ} {h : Setup x S T w Λ L M F} {K : AddSubgroup G} [Fintype K]

namespace Family
variable {d : Family h K} {p t : (G ⧸ K) → Equiv.Perm K} {r : Report} {a b : I ≃ G}

def Reply (d : Family h K) (p t : (G ⧸ K) → Equiv.Perm K)
    (r : Report) (a out : I ≃ G) :=
  ∃ (u : (G ⧸ K) → G) (M N : Matching I G) (c : ℕ) (b : Report),
    (∀ q, QuotientAddGroup.mk' K (u q) = q) ∧ M.used = d.B ∧ M.Valid d.y ∧
    (∀ i : ↥d.B, M.src i = u (d.slots i).1 - (p (d.slots i).1 (d.slots i).2).val ∧
      M.dest d.y i = u (d.slots i).1 + (t (d.slots i).1 (d.slots i).2).val + d.a) ∧
    Exec d.y M N c ∧ N.Valid d.y ∧ N.used = d.C ∧ c ≤ 2*Fintype.card G ∧
    Completed h d.y (lifted (univ \ d.V) N) b a out ∧ r = b.add c
theorem Returned.output (run : d.Returned p t r) : ∃ a b, d.Reply p t r a b := by
  obtain ⟨u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,act,eq⟩ := run
  obtain ⟨a,b,done⟩ := act.completed
  exact ⟨a,b,u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,done,eq⟩

theorem Reply.sum (run : d.Reply p t r a b) : ∀ i, x i = a i + b i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,done,_⟩ := run
  exact done.sum

abbrev Returns (K : AddSubgroup G) :=
  ((G ⧸ K) → Equiv.Perm K) × ((G ⧸ K) → Equiv.Perm K)

def allowed (d : Family h K) (z : Returns K) := d.Answers z.1 z.2

def Post (d : Family h K) (f : Returns K → Report) :=
  ∀ z, d.allowed z → d.Returned z.1 z.2 (f z)

theorem post (d : Family h K) : ∃ f, d.Post f := by
  classical
  let _ : Nonempty Report := ⟨Report.fixed 0 0⟩
  choose! f law using (fun (z : Returns K) (sums : d.allowed z) => d.respond sums)
  exact ⟨f,law⟩

variable [Fintype (G ⧸ K)]

def total (_d : Family h K) (kids : (G ⧸ K) → Report) :=
  familyReport kids (returnCap (Fintype.card G) L Λ)

theorem Post.dominates {f : Returns K → Report} (ok : d.Post f)
    {kids : (G ⧸ K) → Report} {m : ℕ} {u : ℝ} {μ : (Returns K → ℝ) → ℝ}
    (law : Support.Moment d.allowed u μ) (cap : u ≤ 1) (low : 1-failures kids m ≤ u) :
    (∑ j, (kids j).cost m) + μ (fun z => (f z).cost m) ≤ (d.total kids).cost m ∧
    (d.total kids).done m ≤ μ (fun z => (f z).done m) := by
  apply family_dominates law cap low
  · unfold returnCap finalCap
    positivity
  exact fun z hz => (ok z hz).bound.2

theorem total_check (d : Family h K) {kids : (G ⧸ K) → Report} {b : ℝ}
    (solved : ∀ i, Solves (d.z i) (kids i) (Fintype.card K * b)) :
    Solves x (d.total kids) (Fintype.card G * b + returnCap (Fintype.card G) L Λ) := by
  have limits := family_limits (r:=kids) (b:=returnCap (Fintype.card G) L Λ)
    (fun i => ⟨(solved i).1,(solved i).2.1⟩)
  choose p t good using fun i => (solved i).2.2.2
  obtain ⟨_,result⟩ := d.respond (p:=p) (t:=t) good
  refine ⟨limits,rfl,add_le_add ?_ le_rfl,result.bound.1.2.2.2⟩
  have order : Fintype.card (G ⧸ K) * Fintype.card K = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using order_identity K
  have pay := Finset.sum_le_sum (s:=univ) (fun i _ => (solved i).2.2.1)
  rwa [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,order] at pay

end Family
end ModularGame.Reserve
