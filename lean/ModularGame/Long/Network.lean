import ModularGame.Long.Boundary
import ModularGame.ShortPaths

/-!
# Integral routing from an arbitrary supply

The back arc requests F units. It is allowed to be smaller than
the total amount offered at the input vertices.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Flow Flow.Split

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {T : Finset G}
  {F B C : ℕ} {σ : Equiv.Perm G} {s : G → ℕ} {f : Arc G → ℕ}

def caps (s : G → ℕ) (T : Finset G) (F B C : ℕ) : Arc G → ℕ
  | .inl _ => F
  | .inr (.inl q) => s q
  | .inr (.inr (.inl _)) => C
  | .inr (.inr (.inr (.inl _))) => B
  | .inr (.inr (.inr (.inr (_,g)))) => if g ∈ T then F else 0

def graph (s : G → ℕ) (T : Finset G) (F B C : ℕ) (σ : Equiv.Perm G) :
    Network (Vertex G) (Arc G) where
  tail := tail
  head := head σ
  cap := caps s T F B C
  required := Sum.isLeft

variable [Fintype G]

theorem lower (s : G → ℕ) (T : Finset G) (F B C : ℕ) (σ : Equiv.Perm G) (W : Finset (Vertex G)) :
    (graph s T F B C σ).lower W =
      if sink ∉ W ∧ source ∈ W then F else 0 := by
  simp [Network.lower,graph,Fintype.sum_sum_type,head,tail,caps]

def crossing (s : G → ℕ) (T : Finset G) (F B C : ℕ) (A U : Finset G) (σ : Equiv.Perm G) :=
  (∑ q ∈ univ \ A, s q) + C * (A \ U).card + B * U.card +
    ∑ q ∈ U, ∑ g ∈ T, if σ.symm q + g ∈ A then 0 else F

theorem upper (s : G → ℕ) (T : Finset G) (F B C : ℕ) (σ : Equiv.Perm G)
    {W : Finset (Vertex G)} (hs : source ∈ W) (ht : sink ∉ W) :
    (graph s T F B C σ).upper W =
      crossing s T F B C (inputs W) (outputs W) σ := by
  simp only [Network.upper,graph,Fintype.sum_sum_type,Fintype.sum_prod_type,tail,head,
    caps,hs,ht,false_and,true_and,not_false_eq_true,and_true,ite_false,sum_const_zero,zero_add]
  unfold crossing
  have one : ∑ q, (if minus q ∉ W then s q else 0) =
      ∑ q ∈ univ \ inputs W, s q := by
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

theorem integral (cuts : ∀ A U, F ≤ crossing s T F B C A U σ) :
    ∃ f, (graph s T F B C σ).Circulation f := by
  apply Network.circulation
  intro W
  rw [lower]
  split
  next hi => rw [upper s T F B C σ hi.2 hi.1]; exact cuts _ _
  exact Nat.zero_le _

theorem balance (ok : (graph s T F B C σ).Circulation f) :
    Balance σ T (fun q => f (feed q)) (fun q => f (gate q)) (fun q => f (drain q))
      (fun e => f (link e.1 e.2)) := by
  constructor
  · intro q
    have e := ok.conserved (minus q)
    simpa [graph,head,tail,Fintype.sum_sum_type,source,sink,minus,plus,
      feed,gate,link,sumAt,toVertex] using e
  · intro q
    have e := ok.conserved (plus q)
    symm
    simpa [graph,head,tail,Fintype.sum_sum_type,source,sink,minus,plus,
      gate,drain,link,sumAt] using e
  · intro e pos
    have edge : 0 < caps s T F B C (link e.1 e.2) := pos.trans_le (ok.bounded _)
    by_contra no
    simp [caps,link,no] at edge

theorem total (ok : (graph s T F B C σ).Circulation f) :
    (∑ q, f (feed q)) = F := by
  have e := ok.conserved source
  have size : f back = F := ok.forced back rfl
  rw [← size]
  symm
  simpa [graph,head,tail,Fintype.sum_sum_type,source,sink,minus,plus,feed,back] using e

end ModularGame.Long
