import ModularGame.Completion
import ModularGame.Support.Distribution
import ModularGame.SampleLoss

/-!
# Query bounds for deciding feasibility

A fixed random tape determines the answer and the set of inspected
positions at each input. Only this finite record is needed for the
lower bound. Inspecting a position repeatedly still counts only once
in the lower bound. We also give the direct n-probe decision tree.
-/
open Finset
noncomputable section
namespace ModularGame.Decision
open Support Samples

variable {I G : Type*}

structure Record (I G : Type*) where
  answer : (I → G) → Bool
  read : (I → G) → Finset I

def Consistent (r : Record I G) :=
  ∀ x y, (∀ i ∈ r.read x, x i = y i) → r.answer x = r.answer y

instance [Finite I] [Finite G] : Finite (Record I G) := by
  apply Finite.of_injective (fun r : Record I G => (r.answer,r.read))
  rintro ⟨_,_⟩ ⟨_,_⟩ eq
  simpa using eq

inductive Tree (I G : Type*)
  | stop (b : Bool)
  | ask (i : I) (rest : G → Tree I G)

namespace Tree

def run (x : I → G) : Tree I G → Bool
  | .stop b => b
  | .ask i rest => run x (rest (x i))

def probes (x : I → G) : Tree I G → List I
  | .stop _ => []
  | .ask i rest => i :: probes x (rest (x i))

variable [DecidableEq I]

def record (q : Tree I G) : Record I G :=
  ⟨fun x => run x q,fun x => (probes x q).toFinset⟩

theorem consistent (q : Tree I G) : Consistent q.record := by
  intro x y same
  induction q with
  | stop => rfl
  | ask i rest ih =>
    change run x (.ask i rest) = run y (.ask i rest)
    have eq : x i = y i := same i (by simp [record,probes])
    rw [run,run,← eq]
    apply ih
    intro j hj
    exact same j (by simpa [record,probes] using (Or.inr (List.mem_toFinset.mp hj) :
      j = i ∨ j ∈ probes x (rest (x i))))

variable [AddCommGroup G] [DecidableEq G]

def sumTree (a : G) : List I → Tree I G
  | [] => .stop (decide (a = 0))
  | i :: is => .ask i (fun g => sumTree (a+g) is)

omit [DecidableEq I] in
theorem sum_run (l : List I) (x : I → G) (a : G) :
    (run x (sumTree a l) = true ↔ a + (l.map x).sum = 0) ∧ probes x (sumTree a l) = l := by
  induction l generalizing a with
  | nil => simp [sumTree,run,probes]
  | cons i l ih =>
    rw [sumTree,run,probes,List.map_cons,List.sum_cons,← add_assoc]
    exact ⟨(ih (a+x i)).1,congrArg (i :: ·) (ih (a+x i)).2⟩

omit [DecidableEq I] in
theorem optimal [Fintype I] [Fintype G] (size : Fintype.card I = Fintype.card G) :
    ∃ q : Tree I G, ∀ x : I → G, (run x q = true ↔ ∃ a b : I ≃ G, ∀ i, x i = a i+b i) ∧
      (probes x q).length = Fintype.card G := by
  refine ⟨sumTree 0 univ.toList,fun x => ?_⟩
  obtain ⟨yes,all⟩ := sum_run univ.toList x 0
  rw [hall size x,all,length_toList,card_univ,size]
  simpa only [zero_add,sum_map_toList,eq_self,and_true] using yes

end Tree

variable [Fintype I] [AddCommGroup G] [Fintype G] [DecidableEq I]

def changed (i : I) (g : G) : I → G := fun j => if j = i then g else 0
def Feasible (x : I → G) := ∃ a b : I ≃ G, ∀ j, x j = a j + b j

omit [DecidableEq I] in
theorem feasible (size : Fintype.card I = Fintype.card G) : Feasible (0 : I → G) :=
  (hall size _).mpr (by simp)

theorem infeasible (size : Fintype.card I = Fintype.card G) (i : I) {g : G} (ne : g ≠ 0) :
    ¬Feasible (changed i g) := by
  intro yes
  apply ne
  simpa only [changed,sum_ite_eq',mem_univ,ite_true] using (hall size _).mp yes

variable {μ : (Record I G → ℝ) → ℝ} {ε : ℝ} {r : Record I G}

def Risk (μ : (Record I G → ℝ) → ℝ) (ε : ℝ) :=
  ∀ x : I → G, μ (fun r => flag (¬(r.answer x = true ↔ Feasible x))) ≤ ε

omit [Fintype I] [Fintype G] in
theorem agree (valid : Consistent r) (g : G) {i : I} (no : i ∉ r.read 0) :
    r.answer 0 = r.answer (changed i g) :=
  valid _ _ (fun j hj => by
    have ne : j ≠ i := fun e => no (e ▸ hj)
    simp [changed,ne])

theorem deterministic (size : Fintype.card I = Fintype.card G) (big : 1 < Fintype.card G)
    (valid : Consistent r) (exactAnswer : ∀ x, r.answer x = true ↔ Feasible x) :
    r.read 0 = univ := by
  have := Fintype.one_lt_card_iff_nontrivial.mp big
  obtain ⟨g,ne⟩ := exists_ne (0:G)
  apply eq_univ_of_forall
  intro i
  by_contra miss
  exact infeasible size i ne ((exactAnswer _).mp ((agree valid g miss).symm.trans
    ((exactAnswer _).mpr (feasible size))))

theorem inspected (size : Fintype.card I = Fintype.card G) (big : 1 < Fintype.card G)
    (law : Moment Consistent 1 μ) (err : Risk μ ε) (i : I) :
    1-2*ε ≤ μ (fun r => flag (i ∈ r.read 0)) := by
  have := Fintype.one_lt_card_iff_nontrivial.mp big
  obtain ⟨g,ne⟩ := exists_ne (0:G)
  let fail (x : I → G) (r : Record I G) := flag (¬(r.answer x = true ↔ Feasible x))
  let read (r : Record I G) := flag (i ∈ r.read 0)
  have coupled : μ (fun _ => 1) ≤ μ (fun r => read r + (fail 0 r + fail (changed i g) r)) := by
    refine law.mono fun r valid => ?_
    by_cases hit : i ∈ r.read 0
    · have eq : read r = 1 := flag_of hit
      rw [eq]
      exact le_add_of_nonneg_right (add_nonneg (flag_nn _) (flag_nn _))
    have same := agree valid g hit
    have out := infeasible size i ne
    have yes := feasible size
    unfold read fail
    by_cases ok : r.answer 0 = true <;>
      simp [flag,hit,yes,out,← same,ok]
  rw [law.constant,law.plus read,law.plus (fail 0)] at coupled
  have p : μ (fail 0) ≤ ε := err _
  have q : μ (fail (changed i g)) ≤ ε := err _
  change _ ≤ μ read
  linarith only [coupled,p,q]

theorem expected_reads (size : Fintype.card I = Fintype.card G) (big : 1 < Fintype.card G)
    (law : Moment Consistent 1 μ) (err : Risk μ ε) :
    Fintype.card G * (1-2*ε) ≤ μ (fun r => ((r.read 0).card:ℝ)) := by
  let f (i : I) (r : Record I G) := flag (i ∈ r.read 0)
  have count : (fun r : Record I G => ((r.read 0).card:ℝ)) = fun r => ∑ i, f i r := by
    funext r
    rw [← sum_subset (subset_univ (r.read 0)) (fun i _ h => flag_not h :
      ∀ i ∈ univ, i ∉ r.read 0 → f i r = 0)]
    rw [sum_congr rfl (fun i hi => (flag_of hi : f i r = 1)),sum_const,nsmul_eq_mul,mul_one]
  rw [count,law.sum_in univ f]
  have lows := sum_le_sum (s:=univ) (fun i _ => inspected size big law err i)
  rwa [sum_const,card_univ,nsmul_eq_mul,size] at lows

theorem third (size : Fintype.card I = Fintype.card G) (big : 1 < Fintype.card G)
    (law : Moment Consistent 1 μ) (err : Risk μ (1/3)) :
    Fintype.card G / (3:ℝ) ≤ μ (fun r => ((r.read 0).card:ℝ)) := by
  linarith only [expected_reads size big law err]

end ModularGame.Decision
