import ModularGame.Lower.ShortPlan

/-!
# Consecutive occupied sites next to a hole

Directional zones of distinct holes are disjoint. A binary reflected
trace alternates between two such zones, up to the first exceptional
edge. This also handles a single nonbinary displacement.
-/
open Finset ModularGame.Matching
noncomputable section
namespace ModularGame.Lower
namespace Binary
variable {I G : Type*} [AddCommGroup G]
    {M : Matching I G} {x : I → G} {s t u v a b h D : G} {i : I}

/-- Consecutive run in direction b, including its initial hole. -/
inductive Zone (M : Matching I G) (s b : G) : G → Prop
  | start (hole : M.Free s) : Zone M s b s
  | next {u : G} (old : Zone M s b u) (busy : ¬ M.Free (u+b)) : Zone M s b (u+b)

theorem Zone.root (z : Zone M s b u) : M.Free s := by
  induction z with
  | start h => exact h
  | next _ _ ih => exact ih

theorem Zone.free (z : Zone M s b u) (e : M.Free u) : s=u := by
  cases z with
  | start => rfl
  | next _ busy => exact (busy e).elim

theorem Zone.prev (z : Zone M s b u) (busy : ¬ M.Free u) : Zone M s b (u-b) := by
  cases z with
  | start h => exact (busy h).elim
  | next old => simpa using old

theorem Zone.unique (z : Zone M s b u) (z' : Zone M t b u) : s=t := by
  induction z with
  | start h => exact (z'.free h).symm
  | next _ busy ih => exact ih (by simpa using z'.prev busy)

/-- A site is occupied by a specified displacement. -/
def Has (M : Matching I G) (x : I → G) (p d : G) : Prop :=
  ∃ i ∈ M.used, M.src i=p ∧ x i=d

omit [AddCommGroup G] in
theorem Has.busy (z : Has M x u a) : ¬ M.Free u := by
  obtain ⟨i,hi,e,_⟩ := z
  exact fun h => h i hi e

theorem Has.unique (ok : M.Valid x) (z : Has M x u a) (z' : Has M x u b) : a=b := by
  obtain ⟨i,hi,e,rfl⟩ := z
  obtain ⟨j,hj,g,rfl⟩ := z'
  exact congrArg x (ok.left hi hj (e.trans g.symm))

def Fence (M : Matching I G) (x : I → G) (p d : G) := M.Free p ∨ Has M x p d
theorem Fence.excludes (ok : M.Valid x) (f : Fence M x u b) (h : Has M x u a)
    (ne : a ≠ b) : False := by
  rcases f with t|t
  · exact h.busy t
  · exact ne (h.unique ok t)

variable {L : List I} {w : G}

/-- Before hitting the exceptional destination the trace visits only
the two directed runs starting at the selected holes. -/
theorem scan (ok : M.Valid x) (trace : M.Trace x h u L w)
    (z₁ : Zone M s b u) (z₂ : Zone M t (-b) v)
    (f₁ : Fence M x u a) (f₂ : Fence M x v (a+b))
    (eq : h = a+u+v) (ne : b ≠ 0)
    (binary : ∀ i ∈ L, x i = a ∨ x i = a+b ∨ M.dest x i = D) :
    (∀ i ∈ L, Zone M s b (M.src i) ∨ Zone M t (-b) (M.src i)) ∨
    Zone M s b (D-(a+b)) ∨ Zone M t (-b) (D-a) := by
  induction trace generalizing a b s t v with
  | done => exact .inl (by simp)
  | @step i hi L _ _ ih =>
    have e : M.dest x i = a+v := by
      unfold head at eq
      rw [← add_left_inj (h - M.dest x i)]
      calc
        _ = h := by abel
        _ = _ := eq.trans (by abel)
    rcases binary i (.head _) with ex|ex|ex
    · have ei : M.src i = v := by rw [dest,ex] at e; exact add_right_cancel (e.trans (add_comm _ _))
      exact (f₂.excludes ok ⟨i,hi,ei,ex⟩ (by simpa using ne)).elim
    · have ei : M.src i = v + -b := by
        rw [dest,ex] at e
        rw [← add_left_inj (a+b),e]
        abel
      have at_i : Has M x (M.src i) (a+b) := ⟨i,hi,rfl,ex⟩
      have hit : Zone M t (-b) (M.src i) := by
        rw [ei]
        exact .next z₂ (ei ▸ at_i.busy)
      have h' : h = a+b+M.src i+M.head x h i := by rw [head,dest,ex]; abel
      have q := ih hit (show Zone M s (- -b) (M.head x h i) by simpa using z₁)
        (.inr at_i) (by simpa using f₁) h' (neg_ne_zero.mpr ne) (by
          intro j hj
          rcases binary j (.tail _ hj) with g|g|g
          · exact .inr (.inl (by simpa using g))
          · exact .inl g
          · exact .inr (.inr g))
      simp only [neg_neg,add_neg_cancel_right] at q
      rcases q with q | q | q
      · left
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact .inr hit
        · exact (q j hj).symm
      · exact .inr (.inr q)
      · exact .inr (.inl q)
    · exact .inr (.inr (by rwa [← ex,e,add_sub_cancel_left]))


/-- Expanding both draws explicitly. -/
theorem sum_pairs {A R : Type*} [DecidableEq A] [AddCommMonoid R] (S : Finset A)
    (f : A × A → R) :
    ∑ p ∈ S.offDiag, f p = ∑ i ∈ S, ∑ j ∈ S.erase i, f (i,j) := by
  rw [sum_sigma' S (fun i => S.erase i) (fun i j => f (i,j))]
  symm
  refine sum_bij' (fun p _ => (p.1,p.2)) (fun p _ => ⟨p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma,mem_erase] at hp
    exact mem_offDiag.mpr ⟨hp.1,hp.2.2,hp.2.1.symm⟩
  · intro p hp
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hp
    exact mem_sigma.mpr ⟨hi,mem_erase.mpr ⟨ne.symm,hj⟩⟩
  · intro p _; rfl
  · intro p _; rfl
  · intro p _; rfl

theorem swap_pairs {A R : Type*} [AddCommMonoid R] (S : Finset A)
    (f : A × A → R) :
    ∑ p ∈ S.offDiag, f p.swap = ∑ p ∈ S.offDiag, f p := by
  have swap (p : A × A) (hp : p ∈ S.offDiag) : p.swap ∈ S.offDiag := by
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨hj,hi,ne.symm⟩
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) swap swap
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem sum_first {A R : Type*} [DecidableEq A] [AddCommMonoid R] (S : Finset A)
    (f : A → R) :
    ∑ p ∈ S.offDiag, f p.1 = (S.card-1) • ∑ i ∈ S, f i := by
  rw [sum_pairs,Finset.smul_sum]
  exact sum_congr rfl fun i hi => by simp only [sum_const,card_erase_of_mem hi]

theorem sum_second {A R : Type*} [DecidableEq A] [AddCommMonoid R] (S : Finset A)
    (f : A → R) :
    ∑ p ∈ S.offDiag, f p.2 = (S.card-1) • ∑ i ∈ S, f i := by
  rw [← sum_first]
  exact swap_pairs S (fun p => f p.1)

open scoped Classical
def ray (M : Matching I G) (s b : G) := M.used.filter (fun i => Zone M s b (M.src i))
variable [Fintype G] [DecidableEq G] [DecidableEq I]

open scoped Classical
def weight (M : Matching I G) (b D s : G) :=
  (ray M s b).card + if Zone M s b D then Fintype.card G else 0

theorem weight_le (ok : M.Valid x) (b D : G) :
    ∑ s ∈ M.holes, weight M b D s ≤ 2*Fintype.card G := by
  classical
  have dis : (↑M.holes : Set G).PairwiseDisjoint (fun s => ray M s b) := by
    intro s _ t _ ne
    apply disjoint_left.mpr
    exact fun _ h h' => ne ((mem_filter.mp h).2.unique (mem_filter.mp h').2)
  have old : (M.holes.biUnion fun s => ray M s b) ⊆ M.used := by
    intro i hi
    obtain ⟨_,_,hi⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hi).1
  have one : (M.holes.filter fun s => Zone M s b D).card ≤ 1 :=
    card_le_one.mpr (fun _ h _ h' => (mem_filter.mp h).2.unique (mem_filter.mp h').2)
  unfold weight
  rw [sum_add_distrib,← card_biUnion dis,← sum_filter,sum_const,smul_eq_mul,two_mul]
  exact Nat.add_le_add ((card_le_card old).trans ok.card_used_le) (by simpa using Nat.mul_le_mul_right (Fintype.card G) one)

theorem toll_weight (ok : M.Valid x) (ne : b ≠ 0) (hp : (s,t) ∈ M.holes.offDiag)
    (next : x i = a) (binary : ∀ j ∈ M.used, x j = a ∨ x j = a+b ∨ M.dest x j = D) :
    M.toll x i (s,t) ≤ weight M b (D-(a+b)) s + weight M (-b) (D-a) t := by
  classical
  obtain ⟨hs,ht,_⟩ := mem_offDiag.mp hp
  have fs : M.Free s := mem_holes.mp hs
  have ft : M.Free t := mem_holes.mp ht
  obtain ⟨V,u,tr⟩ := trace_exists ok fs (x i+s+t)
  have ex (j : I) (hj : j ∈ V) := binary j (tr.member_depth .stop hj).1
  have le : M.toll x i (s,t) ≤ Fintype.card G := le_trans toll_le ok.card_used_le
  unfold weight
  rcases scan ok tr (.start fs) (.start ft) (.inl fs) (.inl ft) (by rw [next]) ne ex with z|z|z
  · have sub : M.path x (x i+s+t) s ⊆ ray M s b ∪ ray M t (-b) := by
      intro j hj
      have m := path_subset hj
      rw [← tr.toFinset_eq ok fs,List.mem_toFinset] at hj
      exact mem_union.mpr ((z j hj).imp (fun h => mem_filter.mpr ⟨m,h⟩)
        (fun h => mem_filter.mpr ⟨m,h⟩))
    exact ((card_le_card sub).trans (card_union_le _ _)).trans (by omega)
  · rw [ite_eq_left z]
    omega
  · rw [ite_eq_left z]
    omega

end Binary
end ModularGame.Lower
