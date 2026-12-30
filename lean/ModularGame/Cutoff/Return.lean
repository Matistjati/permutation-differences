import ModularGame.Cutoff.Early
import ModularGame.Cutoff.Correction

/-!
# Common cutoff for independent coset calls and their continuation

Each child uses the same cutoff. A complete tuple triggers the
particular repairs and correction chosen for that tuple. We charge
every child, even if a different call has reached the cutoff.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Cutoff
open Support Outputs Reserve Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {S : Finset G}
  {T w Λ L M F : ℕ} {h : Setup x S T w Λ L M F}
  {K : AddSubgroup G} [Fintype K] {d : Family h K} {z : Family.Returns K}
  {r : Report} {E : Answers I G}

def Assembled (d : Family h K) (z : Family.Returns K) (a : Run (Pair I G)) :=
  ∃ (u : (G ⧸ K) → G) (M N : Matching I G) (c : ℕ) (b : Run (Pair I G)),
    (∀ q, QuotientAddGroup.mk' K (u q) = q) ∧ M.used = d.B ∧ M.Valid d.y ∧
    (∀ i : ↥d.B, M.src i = u (d.slots i).1 - (z.1 (d.slots i).1 (d.slots i).2).val ∧
      M.dest d.y i = u (d.slots i).1 + (z.2 (d.slots i).1 (d.slots i).2).val + d.a) ∧
    Exec d.y M N c ∧ N.Valid d.y ∧ N.used = d.C ∧ c ≤ 2*Fintype.card G ∧
    Corrected h d.y (lifted (univ \ d.V) N) b ∧ a = b.add c

theorem assemble (a : d.Answered z.1 z.2 r E) :
    ∃ b, Assembled d z b ∧ Same (Sums x) ⟨E,r.cost⟩ b := by
  obtain ⟨u,M,N,c,v,hu,used,ok,map,proc,valid,all,cap,act,rfl⟩ := a
  obtain ⟨b,step,comp⟩ := correct act
  exact ⟨_,⟨u,M,N,c,b,hu,used,ok,map,proc,valid,all,cap,step,rfl⟩,comp.add (Nat.cast_nonneg c)⟩

variable [Fintype (G ⧸ K)]
  {f : Family.Returns K → Report} {g : Family.Returns K → Answers I G}
  {out : (G ⧸ K) → Answers K K} {paid : (G ⧸ K) → ℕ → ℝ}
  {kids : (G ⧸ K) → Run (Pair K K)}

def Returned (d : Family h K) (kids : (G ⧸ K) → Run (Pair K K)) (a : Run (Pair I G)) :=
  ∃ (next : Family.Returns K → Run (Pair I G)),
    (∀ z, d.allowed z → Assembled d z (next z)) ∧ a = (parallel kids collect).bind next

theorem returns (post : ReturnsLaw d f g)
    (calls : ∀ i, Same (Sums (d.z i)) ⟨out i,paid i⟩ (kids i)) :
    ∃ b, Returned d kids b ∧
      Same (Sums x) ⟨thenDraw (together out collect) g,
        familyPrice paid f (together out collect)⟩ b := by
  classical
  choose! next grammar act using fun z hz => assemble (z:=z) (post z hz)
  have par := common_parallel (valid:=fun i => Sums (d.z i))
    (kids:=fun i => ⟨out i,paid i⟩) (kids':=kids) calls collect
  refine ⟨_,⟨next,grammar,rfl⟩,par.bind (f:=fun z => ⟨g z,(f z).cost⟩) ?_⟩
  rintro z ⟨a,ha,rfl⟩
  exact act _ (fun i => ha i)

end ModularGame.Cutoff
