import ModularGame.Blend.Pivot.Move

/-!
# Invariants of successive basis exchanges

The processed set contains every current basis column. A nonbasic
variable is either untouched or fixed to an endpoint. This is the
invariant needed for a common denominator throughout one level.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot
variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

structure State (P : Matrix I J ℤ) (h u : J → ℚ) (S : Finset J)
    (b : I → J) (x : J → ℚ) : Prop where
  inj : Function.Injective b
  nonsing : (square P b).det ≠ 0
  box : ∀ j, 0 ≤ x j ∧ x j ≤ h j
  used : ∀ i, b i ∈ S
  rest : ∀ j, j ∉ S → x j = u j
  frozen : ∀ j ∈ S, j ∉ Set.range b → x j = 0 ∨ x j = h j
  total : ∀ a, ∑ j, x j*(P a j:ℚ) = ∑ j, u j*(P a j:ℚ)

variable {P : Matrix I J ℤ} {b : I → J} {x h u : J → ℚ} {S : Finset J}
  {e : J} {t : ℚ} {d : I → ℚ}

structure Motion (P : Matrix I J ℤ) (h : J → ℚ) (b : I → J) (x : J → ℚ)
    (e : J) (d : I → ℚ) (t : ℚ) : Prop where
  unit : h e = 1
  hit : Meets (h ∘ b) (x ∘ b) d (x e) t
  slope : ∀ a, ∑ i, (P a (b i):ℚ)*d i = -(P a e:ℚ)

omit [DecidableEq J] in
theorem State.outside (q : State P h u S b x) (new : e ∉ S) : e ∉ Set.range b := by
  rintro ⟨i,rfl⟩
  exact new (q.used i)

def Pick (b : I → J) (e : J) (h x : J → ℚ) (d : I → ℚ) (t : ℚ) (k : I → J) :=
  (x e+t = 1 ∧ k = b) ∨ ∃ i, d i ≠ 0 ∧
    (x (b i)+t*d i = 0 ∨ x (b i)+t*d i = h (b i)) ∧ k = Function.update b i e

theorem State.apply (q : State P h u S b x) (new : e ∉ S)
    (m : Motion P h b x e d t) {k : I → J} (pick : Pick b e h x d t k)
    (nz : (square P k).det ≠ 0) : State P h u (insert e S) k (change b e x d t) := by
  have fresh := q.outside new
  refine ⟨?_,nz,changed_box q.inj fresh q.box m.unit m.hit,?_,?_,?_,?_⟩
  · rcases pick with ⟨_,rfl⟩|⟨i,_,_,rfl⟩
    · exact q.inj
    exact exchange q.inj fresh i
  · intro j
    rcases pick with ⟨_,rfl⟩|⟨i,_,_,rfl⟩
    · exact mem_insert_of_mem (q.used _)
    by_cases eq : j = i
    · rw [eq,Function.update_self]
      exact mem_insert_self _ _
    rw [Function.update_of_ne eq]
    exact mem_insert_of_mem (q.used _)
  · intro j out
    have r := not_or.mp (mt mem_insert.mpr out)
    rw [fixed r.1 (q.outside r.2),q.rest _ r.2]
  · intro j used off
    rcases pick with ⟨hit,rfl⟩|⟨i,_,hit,rfl⟩
    · by_cases je : j = e
      · rw [je,input fresh,hit,m.unit]
        exact .inr rfl
      rw [fixed je off]
      exact q.frozen j ((mem_insert.mp used).resolve_left je) off
    rcases leaving q.inj fresh hit off with ⟨ne,out,eq⟩|endpt
    · rw [eq]
      exact q.frozen j ((mem_insert.mp used).resolve_left ne) out
    exact endpt
  intro a
  exact (conserved q.inj (fun j => (P a j:ℚ)) (m.slope a)).trans (q.total _)

inductive Steps (P : Matrix I J ℤ) (h u : J → ℚ) (S : Finset J) (b : I → J) :
    Finset J → (I → J) → (J → ℚ) → Prop
  | start (ok : State P h u S b u) : Steps P h u S b ∅ b u
  | append {T : Finset J} {a k : I → J} {x : J → ℚ} {e : J} {t : ℚ} {d : I → ℚ}
      (before : Steps P h u S b T a x) (new : e ∉ S ∪ T)
      (move : Motion P h a x e d t) (which : Pick a e h x d t k)
      (nz : (square P k).det ≠ 0) : Steps P h u S b (insert e T) k (change a e x d t)

theorem Steps.state {T : Finset J} {k : I → J} (run : Steps P h u S b T k x) :
    State P h u (S ∪ T) k x := by
  induction run with
  | start q => simpa only [union_empty] using q
  | append _ nw m pick nz ih =>
    rw [union_insert]
    exact ih.apply nw m pick nz

end ModularGame.Blend.Pivot
