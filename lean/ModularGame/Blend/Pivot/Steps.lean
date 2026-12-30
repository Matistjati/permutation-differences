import ModularGame.Blend.Pivot.State
import ModularGame.Blend.Tableau

/-!
# Processing one column per step

A direction is read from the current integer tableau. The leaving
column, if any, has a nonzero pivot. The recursion visits each
prescribed column once and permits arbitrary tie breaking.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot
variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  {P : Matrix I J ℤ} {b : I → J} {x h u : J → ℚ} {S : Finset J} {e : J}

omit [DecidableEq J] in
theorem advance (q : State P h u S b x) (one : h e = 1) :
    ∃ (d : I → ℚ) (t : ℚ) (k : I → J), Motion P h b x e d t ∧
      Pick b e h x d t k ∧ (square P k).det ≠ 0 := by
  let U := square P b
  let d (i : I) := -(Tableau.Z U P i e:ℚ)/(U.det:ℚ)
  have old : InBox (x e) := (show 0 ≤ x e ∧ x e ≤ 1 by rw [← one]; exact q.box e)
  obtain ⟨t,mt⟩ := first (h ∘ b) (x ∘ b) d (x e) (fun i => q.box _) old
  have move : Motion P h b x e d t :=
    ⟨one,mt,fun a => Tableau.slope U P e q.nonsing a⟩
  rcases mt.2.2.2 with done|⟨i,nz,hit⟩
  · exact ⟨d,t,b,move,Or.inl ⟨done,rfl⟩,q.nonsing⟩
  refine ⟨d,t,Function.update b i e,move,Or.inr ⟨i,nz,hit,rfl⟩,?_⟩
  rw [replace,Tableau.pivot_det]
  intro zero
  apply nz
  simp only [d,U,zero,Int.cast_zero,neg_zero,zero_div]

theorem process (start : State P h u S b u) (T : Finset J)
    (real : ∀ j ∈ T, j ∉ S ∧ h j = 1) :
    ∃ k x, Steps P h u S b T k x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨_,_,Steps.start start⟩
  | @insert j T new ih =>
    obtain ⟨k,x,before⟩ := ih (fun v hv => real v (mem_insert_of_mem hv))
    obtain ⟨unused,one⟩ := real j (mem_insert_self _ _)
    obtain ⟨d,t,k',m,pick,nz⟩ := advance before.state one
    exact ⟨_,_,before.append (fun he => (mem_union.mp he).elim unused new) m pick nz⟩

end ModularGame.Blend.Pivot
