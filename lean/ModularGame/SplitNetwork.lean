import ModularGame.Circulation
import ModularGame.ProbCut

/-!
# Integral flow in the split network

A required arc from the sink back to the source records the total
flow value. The other arcs are precisely supply, gates, exits, and
transitions. Unavailable transitions have capacity zero.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

abbrev Vertex (G : Type*) := Bool ⊕ (Bool × G)
abbrev Arc (G : Type*) := Unit ⊕ G ⊕ G ⊕ G ⊕ (G × G)

variable {G : Type*}

def source : Vertex G := .inl false
def sink : Vertex G := .inl true
def minus (q : G) : Vertex G := .inr (false,q)
def plus (q : G) : Vertex G := .inr (true,q)
def back : Arc G := .inl ()
def feed (q : G) : Arc G := .inr (.inl q)
def gate (q : G) : Arc G := .inr (.inr (.inl q))
def drain (q : G) : Arc G := .inr (.inr (.inr (.inl q)))
def link (q g : G) : Arc G := .inr (.inr (.inr (.inr (q,g))))

def tail : Arc G → Vertex G
  | .inl _ => sink
  | .inr (.inl _) => source
  | .inr (.inr (.inl q)) => minus q
  | .inr (.inr (.inr (.inl q))) => plus q
  | .inr (.inr (.inr (.inr (q,_)))) => plus q

variable [AddCommGroup G] [DecidableEq G] {D T H : Finset G}
  {R B C : ℕ} {σ : Equiv.Perm G}

def head (σ : Equiv.Perm G) : Arc G → Vertex G
  | .inl _ => source
  | .inr (.inl q) => minus q
  | .inr (.inr (.inl q)) => plus q
  | .inr (.inr (.inr (.inl _))) => sink
  | .inr (.inr (.inr (.inr (q,g)))) => minus (σ.symm q+g)

def supplyAt (H D : Finset G) (R : ℕ) (q : G) :=
  R * (H.filter (fun t => q-t ∈ D)).card

def target (H D : Finset G) (R : ℕ) := H.card * (R*D.card)

def capacity (H D T : Finset G) (R B C : ℕ) : Arc G → ℕ
  | .inl _ => target H D R
  | .inr (.inl q) => supplyAt H D R q
  | .inr (.inr (.inl _)) => C
  | .inr (.inr (.inr (.inl _))) => B
  | .inr (.inr (.inr (.inr (_,g)))) => if g ∈ T then target H D R else 0

def network (H D T : Finset G) (R B C : ℕ) (σ : Equiv.Perm G) :
    Network (Vertex G) (Arc G) where
  tail := tail
  head := head σ
  cap := capacity H D T R B C
  required := Sum.isLeft

variable [Fintype G]

theorem lower (H D T : Finset G) (R B C : ℕ) (σ : Equiv.Perm G) (W : Finset (Vertex G)) :
    (network H D T R B C σ).lower W =
      if sink ∉ W ∧ source ∈ W then target H D R else 0 := by
  simp [Network.lower,network,Fintype.sum_sum_type,head,tail,capacity]

def inputs (W : Finset (Vertex G)) := univ.filter (fun q => minus q ∈ W)
def outputs (W : Finset (Vertex G)) := univ.filter (fun q => plus q ∈ W)

omit [AddCommGroup G] in
theorem in_inputs (W : Finset (Vertex G)) (q : G) :
    q ∈ inputs W ↔ minus q ∈ W := by simp [inputs]

omit [AddCommGroup G] in
theorem in_outputs (W : Finset (Vertex G)) (q : G) :
    q ∈ outputs W ↔ plus q ∈ W := by simp [outputs]

def arcCost (H D T : Finset G) (R B C : ℕ) (A U : Finset G) (σ : Equiv.Perm G) :=
  (∑ q ∈ univ \ A, supplyAt H D R q) + C * (A \ U).card + B * U.card +
    ∑ q ∈ U, ∑ g ∈ T, if σ.symm q + g ∈ A then 0 else target H D R

theorem upper (H D T : Finset G) (R B C : ℕ) (σ : Equiv.Perm G)
    {W : Finset (Vertex G)} (hs : source ∈ W) (ht : sink ∉ W) :
    (network H D T R B C σ).upper W =
      arcCost H D T R B C (inputs W) (outputs W) σ := by
  simp only [Network.upper,network,Fintype.sum_sum_type,Fintype.sum_prod_type,tail,head,
    capacity,hs,ht,false_and,true_and,not_false_eq_true,and_true,ite_false,sum_const_zero,zero_add]
  unfold arcCost
  have one : ∑ q, (if minus q ∉ W then supplyAt H D R q else 0) =
      ∑ q ∈ univ \ inputs W, supplyAt H D R q := by
    rw [← sum_filter]
    congr 1
    ext q
    simp [in_inputs]
  have two : ∑ q, (if minus q ∈ W ∧ plus q ∉ W then C else 0) =
      C * (inputs W \ outputs W).card := by
    rw [← sum_filter,show univ.filter (fun q => minus q ∈ W ∧ plus q ∉ W)
      = inputs W \ outputs W by ext q; simp [in_inputs,in_outputs],sum_const,smul_eq_mul,mul_comm]
  have three : ∑ q, (if plus q ∈ W then B else 0) = B * (outputs W).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  erw [one,two,three]
  simp only [← add_assoc]
  congr 1
  rw [outputs,sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases h : plus q ∈ W
  · rw [ite_eq_left h]
    have expand (f : G → ℕ) : ∑ g ∈ T, f g = ∑ g, if g ∈ T then f g else 0 := by
      rw [sum_ite_mem,univ_inter]
    rw [expand]
    apply sum_congr rfl
    intro g _
    by_cases h1 : g ∈ T <;> by_cases h2 : minus (σ.symm q+g) ∈ W <;>
      simp [h,h1,h2,in_inputs]
  · simp [h]

theorem realCost (H : Finset G) (dp : 0 < D.card) (T : Finset G) (R B C : ℕ)
    (A U : Finset G) (σ : Equiv.Perm G) :
    (arcCost H D T R B C A U σ : ℝ) =
      cutCost (supply H (R*D.card) (uniform D)) (H.card * ((R:ℝ)*D.card)) B C A U T σ := by
  simp only [arcCost,supplyAt,target,cutCost,uniform_supply H dp]
  push_cast
  rfl

/-- A unit of circulation on the required back arc is one unit of
flow from source to sink in the original network. -/
def Full (H D T : Finset G) (R B C : ℕ) (σ : Equiv.Perm G) :=
  ∃ f, (network H D T R B C σ).Circulation f ∧ f back = target H D R

theorem integral (dp : 0 < D.card) (ok : failed H D T R B C = 0)
    (σ : Equiv.Perm G) : Full H D T R B C σ := by
  have cuts (A U : Finset G) : target H D R ≤ arcCost H D T R B C A U σ := by
    have e : (target H D R:ℝ) ≤ arcCost H D T R B C A U σ := by
      rw [realCost H dp]
      unfold target
      push_cast
      by_contra! small
      unfold failed at ok
      rw [ite_eq_left ⟨A,U,σ,small⟩] at ok
      exact one_ne_zero ok
    exact_mod_cast e
  have good (W : Finset (Vertex G)) :
      (network H D T R B C σ).lower W ≤ (network H D T R B C σ).upper W := by
    rw [lower]
    split
    next hi => rw [upper H D T R B C σ hi.2 hi.1]; exact cuts _ _
    next => exact Nat.zero_le _
  obtain ⟨f,feasible⟩ := (network H D T R B C σ).circulation good
  exact ⟨f,feasible,feasible.forced back rfl⟩

open scoped Classical in
def noFlow (H D T : Finset G) (R B C : ℕ) : ℝ :=
  if ∃ σ, ¬ Full H D T R B C σ then 1 else 0

theorem noFlow_le (H : Finset G) (dp : 0 < D.card) (T : Finset G) (R B C : ℕ) :
    noFlow H D T R B C ≤ failed H D T R B C := by
  by_cases ok : failed H D T R B C = 0
  · have all := integral dp ok
    simp [noFlow,all,ok]
  · have e : failed H D T R B C = 1 := by
      unfold failed at *
      split at ok
      next h => rw [ite_eq_left h]
      next => exact (ok rfl).elim
    rw [e,noFlow]
    split <;> norm_num

variable {I : Type*} {j Q : ℕ} {a : G} {L : ℝ}

/-- The probability that some extending permutation lacks an integral
flow of full value, for the actual process changing the holes. -/
theorem integral_tail (ha : a ∈ D) (big : Fintype.card G < 2^j)
    (lo : D.card ≤ Q) (hi : Q ≤ (reach D).card)
    (ratio : (R:ℝ)*D.card ≤ 2*(Q:ℝ)) (lp : (3*(4*j+1):ℕ) ≤ L)
    (exit : 2*L ≤ B) (through : B + 4*(R:ℝ)*(2*L)^3 ≤ C) :
    ∃ T ⊆ D, a ∈ T ∧ T.card ≤ 4*j+1 ∧
      ∀ (x : I → G) (M : Matching I G), M.Valid x → 0 < M.holes.card → ∀ steps,
        Mixing.forecast x (fun N => noFlow N.holes D T R B C) steps M ≤
          ((j:ℝ)+1) * Fintype.card G *
            errorRate (Fintype.card G) M.holes.card steps Q L := by
  obtain ⟨T,sub,mem,sz,cut⟩ :=
    random_cut (I:=I) ha big lo hi (Nat.cast_nonneg _) ratio lp exit through
  refine ⟨T,sub,mem,sz,?_⟩
  intro x M ok pos steps
  apply le_trans _ (cut x M ok pos steps)
  exact Mixing.forecast_mono x (fun N => noFlow_le N.holes (card_pos.mpr ⟨a,ha⟩) T R B C) M steps

end ModularGame.Flow.Split
