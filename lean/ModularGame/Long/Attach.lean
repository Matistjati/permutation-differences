import ModularGame.Long.FlowCopies

/-!
# Attaching each unit of flow to its own packet
-/
open Finset
noncomputable section
namespace ModularGame.Long.Routed
open Flow.Split Samples
open scoped Classical

variable {G J I α : Type*} [DecidableEq G] [Fintype J]

theorem attach {f : J → G} {y : I → G} {U : Finset I}
    (cap : ∀ w, Append.load f w ≤ freq U y w) :
    ∃ a : J → I, Function.Injective a ∧ ∀ j, a j ∈ U ∧ y (a j) = f j := by
  let T (w : G) := U.filter (fun i => y i = w)
  have size (w : G) : Fintype.card {i // f i = w} ≤ Fintype.card ↥(T w) := by
    rw [Fintype.card_coe,Fintype.card_subtype]
    exact cap w
  let e (w : G) := (Function.Embedding.nonempty_of_card_le (size w)).some
  let a (j : J) := (e (f j) ⟨j,rfl⟩).val
  have point (w : G) (j : J) (eq : f j = w) : (e w ⟨j,eq⟩).val = a j := by subst w; rfl
  have line (j : J) : a j ∈ U ∧ y (a j) = f j := mem_filter.mp (e (f j) ⟨j,rfl⟩).property
  refine ⟨a,?_,line⟩
  intro i j eq
  have same := (line i).2.symm.trans ((congrArg y eq).trans (line j).2)
  exact congrArg Subtype.val ((e (f j)).injective
    (Subtype.ext ((point _ i same).trans (eq.trans (point _ j rfl).symm))))

variable [AddCommGroup G] [Fintype G]
  {σ : Equiv.Perm G} {D U : Finset G} {h : G} {Q j B C F : ℕ}
  {V : Multiset (Journey D σ)} {y : α → G} {z : Draws α U Q j}

structure Association (V : Multiset (Journey D σ)) (y : α → G) (h : G)
    (z : Draws α U Q j) (job : Idx V → Index U Q) : Prop where
  inj : Function.Injective job
  valid : ∀ i, Alive U σ y (h-(job i).1.val) (z (job i))
  endAt : ∀ i, endpoint σ y (h-(job i).1.val) j (z (job i)) = (pathAt V i).start

theorem associate (b : Paths (available σ y h z) D U F B C σ V) :
    ∃ job, Association V y h z job := by
  have le (w : G) :
      Append.load (fun i => (pathAt V i).start) w ≤ available σ y h z w :=
    (starts_card V w).trans_le (b.first w)
  obtain ⟨job,inj,mem⟩ := attach le
  exact ⟨job,inj,fun i => (mem_filter.mp (mem i).1).2,fun i => (mem i).2⟩

end ModularGame.Long.Routed
