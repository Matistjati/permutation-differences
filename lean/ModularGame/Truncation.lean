import ModularGame.PathPacking
import ModularGame.Routes

/-!
# Truncating a walk at the first vacant destination

Index an old assignment by its occupied destinations A. An extension
permutation σ prescribes their sources. A patch assigns the successive
new labels on the occupied part of a path. On reaching a previously
unused destination it ends with an insertion there. Otherwise its last
source is still available for the closing reflection batch.
-/
open Finset
noncomputable section
namespace ModularGame.Flow.Split

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {D T A : Finset G} {σ : Equiv.Perm G} {t : G} {w : Journey T σ}

structure Patch (G : Type*) where
  touch : Finset G
  src : G → G
  close : Bool

structure Patches (A D : Finset G) (w : Journey T σ) (t : G) (p : Patch G) : Prop where
  visited : ∀ q ∈ p.touch, 0 < w.visits q
  placed : ∀ q ∈ p.touch, q - p.src q ∈ D
  root : t ∈ p.touch.image p.src
  old : ∀ q ∈ p.touch, q ∈ A → σ.symm q ∈ p.touch.image p.src ∨ (p.close ∧ q = w.finish)
  length : p.touch.card ≤ w.length
  size : p.touch.card + (if p.close then 1 else 0) = (p.touch ∩ A).card + 1

theorem Journey.visits_start (w : Journey T σ) : 0 < w.visits w.start := by
  cases w <;> simp [visits,start,delta]

theorem patch_vacant (first : w.start-t ∈ D) (empty : w.start ∉ A) :
    ∃ p, Patches A D w t p := by
  let p : Patch G := ⟨{w.start},fun _ => t,false⟩
  refine ⟨p,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    have e : q = w.start := mem_singleton.mp hq
    rw [e]; exact w.visits_start
  · intro q hq
    have e : q = w.start := mem_singleton.mp hq
    rw [e]; exact first
  · exact mem_image.mpr ⟨w.start,mem_singleton_self _,rfl⟩
  · intro q hq old
    exact (empty ((mem_singleton.mp hq) ▸ old)).elim
  · change ({w.start} : Finset G).card ≤ w.length
    rw [card_singleton]; exact w.positive
  · simp [p,empty]

theorem patch_last {v : G} (first : v-t ∈ D) (old : v ∈ A) :
    ∃ p, Patches A D (.stop v : Journey T σ) t p := by
  let p : Patch G := ⟨{v},fun _ => t,true⟩
  refine ⟨p,?_,?_,?_,?_,?_,?_⟩
  · simp [p,Journey.visits,delta]
  · simpa [p] using first
  · exact mem_image.mpr ⟨v,mem_singleton_self _,rfl⟩
  · intro q hq _
    exact Or.inr ⟨rfl,mem_singleton.mp hq⟩
  · simp [p,Journey.length]
  · simp [p,old]

theorem patch_step {a : G} (ha : a ∈ T) (first : σ (w.start-a)-t ∈ D)
    (old : σ (w.start-a) ∈ A) (clear : w.visits (σ (w.start-a)) = 0)
    {p : Patch G} (patch : Patches A D w (σ.symm (σ (w.start-a))) p) :
    ∃ p, Patches A D (.step ha w) t p := by
  let q := σ (w.start-a)
  let r : Patch G := ⟨insert q p.touch,Function.update p.src q t,p.close⟩
  have fresh : q ∉ p.touch := fun hit => (Nat.ne_of_gt (patch.visited q hit)) clear
  have sub : p.touch.image p.src ⊆ r.touch.image r.src := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    have ne : z ≠ q := fun e => fresh (e ▸ hz)
    exact mem_image.mpr ⟨z,mem_insert_of_mem hz,Function.update_of_ne ne _ _⟩
  refine ⟨r,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with e | hit
    · rw [e]
      exact Journey.visits_start (.step ha w)
    · rw [Journey.visits]
      exact (patch.visited _ hit).trans_le (Nat.le_add_left _ _)
  · intro v hv
    rcases mem_insert.mp hv with e | hit
    · rw [e]
      simpa only [r,Function.update_self] using first
    · have ne : v ≠ q := fun e => fresh (e ▸ hit)
      simpa only [r,Function.update_of_ne ne] using patch.placed v hit
  · exact mem_image.mpr ⟨q,mem_insert_self _ _,Function.update_self _ _ _⟩
  · intro v hv prev
    rcases mem_insert.mp hv with e | hit
    · rw [e]
      exact Or.inl (sub patch.root)
    · rcases patch.old v hit prev with entered | ended
      · exact Or.inl (sub entered)
      · exact Or.inr ended
  · rw [Journey.length]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right patch.length 1)
  · have eq : insert q p.touch ∩ A = insert q (p.touch ∩ A) := by
      ext z
      by_cases ze : z=q
      · subst z; simp [q,old]
      · simp [ze]
    have no : q ∉ p.touch ∩ A := fun h => fresh (mem_inter.mp h).1
    change (insert q p.touch).card + (if p.close then 1 else 0) =
      (insert q p.touch ∩ A).card + 1
    rw [eq,card_insert_of_notMem fresh,card_insert_of_notMem no]
    have e := patch.size
    omega

theorem patch_exists (sub : T ⊆ D) (simple : ∀ q, w.visits q ≤ 1)
    (A : Finset G) (first : w.start-t ∈ D) : ∃ p, Patches A D w t p := by
  induction w generalizing t with
  | stop v =>
    by_cases old : v ∈ A
    · exact patch_last first old
    · exact patch_vacant first old
  | @step a ha w ih =>
    by_cases old : σ (w.start-a) ∈ A
    · have free : w.visits (σ (w.start-a)) = 0 := by
        have h := simple (σ (w.start-a))
        rw [Journey.visits,delta,ite_eq_left rfl] at h
        omega
      have tail (q : G) : w.visits q ≤ 1 :=
        (Nat.le_add_left _ _).trans (simple q)
      have next : w.start - σ.symm (σ (w.start-a)) ∈ D := by
        rw [Equiv.symm_apply_apply,sub_sub_cancel]
        exact sub ha
      obtain ⟨p,ok⟩ := ih tail next
      exact patch_step ha first old free ok
    · exact patch_vacant first old

end ModularGame.Flow.Split
