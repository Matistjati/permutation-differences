import ModularGame.Outputs.Correction
import ModularGame.Reserve.Reply

/-!
# Exact output law after recursive subgroup calls

The input representatives, translated slots, repairs and correction
block all belong to a single return. Its extra deterministic charge
does not change the distribution of successful answers.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve.Family
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {S : Finset G}
  {T w Λ L M F : ℕ} {h : Setup x S T w Λ L M F} {K : AddSubgroup G} [Fintype K]
  {d : Family h K} {p t : (G ⧸ K) → Equiv.Perm K} {r : Report}
  {E : ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ}

def Answered (d : Family h K) (p t : (G ⧸ K) → Equiv.Perm K)
    (r : Report) (E : ℕ → (((I ≃ G) × (I ≃ G)) → ℝ) → ℝ) :=
  ∃ (u : (G ⧸ K) → G) (M N : Matching I G) (c : ℕ) (b : Report),
    (∀ q, QuotientAddGroup.mk' K (u q) = q) ∧ M.used = d.B ∧ M.Valid d.y ∧
    (∀ i : ↥d.B, M.src i = u (d.slots i).1 - (p (d.slots i).1 (d.slots i).2).val ∧
      M.dest d.y i = u (d.slots i).1 + (t (d.slots i).1 (d.slots i).2).val + d.a) ∧
    Exec d.y M N c ∧ N.Valid d.y ∧ N.used = d.C ∧ c ≤ 2*Fintype.card G ∧
    Corrects h d.y (lifted (univ \ d.V) N) b E ∧ r = b.add c

theorem Returned.emits (q : d.Returned p t r) : ∃ E, d.Answered p t r E := by
  obtain ⟨u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,act,eq⟩ := q
  obtain ⟨E,out⟩ := act.emits
  exact ⟨E,u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,out,eq⟩

theorem Answered.returned (q : d.Answered p t r E) : d.Returned p t r := by
  obtain ⟨u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,out,eq⟩ := q
  exact ⟨u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,out.resolves,eq⟩

theorem Answered.law (q : d.Answered p t r E) (j : ℕ) :
    Support.Moment (fun z => d.Reply p t r z.1 z.2) (r.done j) (E j) ∧ r.done j ≤ 1 := by
  obtain ⟨u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,out,rfl⟩ := q
  obtain ⟨law,upper⟩ := out.law j
  refine ⟨law.weaken ?_,upper⟩
  intro z done
  exact ⟨u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,done,rfl⟩

theorem Answered.mono (q : d.Answered p t r E)
    {f : (I ≃ G) × (I ≃ G) → ℝ} (nn : ∀ a, 0 ≤ f a) : Monotone (fun j => E j f) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := q
  exact out.mono nn

end ModularGame.Reserve.Family
