import ModularGame.Blend.Pivot.Price

/-!
# Compressing an integral table of interval columns

Adjoin a basis of auxiliary columns fixed to zero. A sequence of
pivots visits every actual column once, preserves every total and
leaves at most one fractional entry per basis column.
-/
open Finset
noncomputable section
namespace ModularGame.Blend.Pivot
variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

def table (F : J → I → ℤ) : Matrix I (I ⊕ J) ℤ :=
  Matrix.of (fun i => Sum.elim (fun a => if i = a then 1 else 0) (fun j => F j i))

def height : I ⊕ J → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)
def start (u : J → ℚ) : I ⊕ J → ℚ := Sum.elim (fun _ => 0) u

def dummy (I J : Type*) [Fintype I] [DecidableEq I] [DecidableEq J] : Finset (I ⊕ J) :=
  univ.image Sum.inl

def realCols (I J : Type*) [Fintype J] [DecidableEq I] [DecidableEq J] : Finset (I ⊕ J) :=
  univ.image Sum.inr

variable (F : J → I → ℤ) (u : J → ℚ)

theorem initial (box : ∀ j, InBox (u j)) :
    State (table F) height (start u) (dummy I J) Sum.inl (start u) := by
  refine ⟨Sum.inl_injective,?_,?_,fun i => mem_image_of_mem _ (mem_univ i),
    fun _ _ => rfl,?_,fun _ => rfl⟩
  · have eq : square (table F) Sum.inl = 1 := by
      ext i a
      simp [square,table,Matrix.one_apply]
    rw [eq,Matrix.det_one]
    exact one_ne_zero
  · rintro (a|j)
    · exact ⟨le_rfl,le_rfl⟩
    exact box j
  intro j hj out
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact (out ⟨i,rfl⟩).elim

def Compressed (F : J → I → ℤ) (u v : J → ℚ) :=
  ∃ (k : I → I ⊕ J) (x : I ⊕ J → ℚ),
    Steps (table F) height (start u) (dummy I J) Sum.inl (realCols I J) k x ∧
    ∀ j, v j = x (.inr j)

theorem compact (box : ∀ j, InBox (u j)) : ∃ v, Compressed F u v := by
  have real (j : I ⊕ J) (hj : j ∈ realCols I J) : j ∉ dummy I J ∧ height j = 1 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    exact ⟨by simp [dummy],rfl⟩
  obtain ⟨k,x,pivots⟩ := process (initial F u box) (realCols I J) real
  exact ⟨fun j => x (.inr j),k,x,pivots,fun _ => rfl⟩

variable {F u} {v : J → ℚ}

theorem Compressed.sound (run : Compressed F u v) :
    (∀ j, InBox (v j)) ∧ (∀ a, ∑ j, v j*(F j a:ℚ) = ∑ j, u j*(F j a:ℚ)) ∧
    (univ.filter (fun j => Fractional (v j))).card ≤ Fintype.card I := by
  obtain ⟨k,x,steps,out⟩ := run
  have q := steps.state
  have left (i : I) : x (.inl i) = 0 := le_antisymm (q.box _).2 (q.box _).1
  refine ⟨fun j => ?_,fun a => ?_,?_⟩
  · rw [out]
    exact q.box _
  · simp_rw [out]
    simpa [Fintype.sum_sum_type,left,table,start] using q.total a
  let A := univ.filter (fun j => Fractional (v j))
  have sub : A.image (Sum.inr : J → I ⊕ J) ⊆ univ.image k := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    by_contra miss
    have old : Sum.inr j ∈ dummy I J ∪ realCols I J :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    have exit : Sum.inr j ∉ Set.range k := by
      rintro ⟨i,hi⟩
      exact miss (mem_image.mpr ⟨i,mem_univ _,hi⟩)
    have frac := (mem_filter.mp hj).2
    rw [out] at frac
    rcases q.frozen _ old exit with zero|one
    · exact frac.1.ne zero.symm
    exact frac.2.ne one
  have le := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Sum.inr_injective,card_univ] at le

end ModularGame.Blend.Pivot
