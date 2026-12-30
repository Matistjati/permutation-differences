import ModularGame.Collect
import ModularGame.Energy

/-!
# Current, free and occupied records

A current record either produces an immediate placement or extends
to one walk per second label. The endpoint fibres of occupied walks
are dominated by the full count vector used during collection.
-/
open Finset
noncomputable section
namespace ModularGame.Many.State
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {S : State I G} {x : I → G} {U X Y : Finset G}
  {p : G × G} {m k Δ : ℕ}

def live (S : State I G) (x : I → G) (X : Finset G) :=
  (S.held ×ˢ X).filter (fun p => S.data p.1 p.2 = owner S.current x (p.1+p.2))

def release (S : State I G) (x : I → G) (X : Finset G) :=
  (S.live x X).filter (fun p => S.data p.1 p.2 = none)

def active (S : State I G) (x : I → G) (X : Finset G) :=
  (S.live x X).filter (fun p => S.data p.1 p.2 ≠ none)

omit [Fintype G] in
theorem live_count (S : State I G) (x : I → G) (X : Finset G) :
    (S.release x X).card + (S.active x X).card + S.lost x X = S.held.card*X.card := by
  rw [release,active,card_filter_add_card_filter_not,live,card_filter,lost,sum_product,
    ← sum_add_distrib]
  have h (t d : G) : (if S.data t d = owner S.current x (t+d) then 1 else 0) +
      S.wrong x t d = 1 := by unfold wrong; split <;> simp
  simp only [← sum_add_distrib,h,sum_const,smul_eq_mul,mul_one]

theorem Quality.cases (good : S.Quality x X Y k Δ) (eq : S.held.card = k) :
    k*X.card ≤ 4*(S.release x X).card ∨ k*X.card ≤ 2*(S.active x X).card := by
  have count := S.live_count x X
  rw [eq] at count
  have stale := good.2.1
  omega

def origin (S : State I G) (p : G × G) := (S.data p.1 p.2).getD 0

def endpoint (S : State I G) (j : (G × G) × G) := S.origin j.1 + j.2

omit [Fintype G] in
theorem active_mem (hp : p ∈ S.active x X) :
    p.1 ∈ S.held ∧ p.2 ∈ X ∧ S.data p.1 p.2 = some (S.origin p) ∧
      owner S.current x (p.1+p.2) = some (S.origin p) := by
  obtain ⟨hl,ne⟩ := mem_filter.mp hp
  obtain ⟨mem,eq⟩ := mem_filter.mp hl
  obtain ⟨t,a⟩ := mem_product.mp mem
  rw [← eq]
  have h : S.data p.1 p.2 = some (S.origin p) := by
    unfold origin
    cases e : S.data p.1 p.2 with
    | none => exact (ne e).elim
    | some _ => rfl
  exact ⟨t,a,h,h⟩

omit [Fintype G] in
theorem release_mem (hp : p ∈ S.release x X) :
    p.1 ∈ S.held ∧ p.2 ∈ X ∧ owner S.current x (p.1+p.2) = none := by
  obtain ⟨hl,no⟩ := mem_filter.mp hp
  obtain ⟨mem,eq⟩ := mem_filter.mp hl
  exact ⟨(mem_product.mp mem).1,(mem_product.mp mem).2,eq.symm.trans no⟩

omit [Fintype G] in
theorem fibre (S : State I G) (x : I → G) (X Y : Finset G) (d : G) :
    freq (S.active x X ×ˢ Y) S.endpoint d ≤ S.counts X Y d := by
  have size : S.counts X Y d =
      ((S.held ×ˢ X).filter (fun p => d ∈ shift Y (S.data p.1 p.2))).card := by
    rw [card_filter,sum_product]
    rfl
  rw [size]
  apply card_le_card_of_injOn Prod.fst
  · intro j hj
    obtain ⟨mem,hit⟩ := mem_filter.mp hj
    obtain ⟨hp,hy⟩ := mem_product.mp mem
    obtain ⟨t,a,old,_⟩ := active_mem hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨t,a⟩,?_⟩
    rw [old,← hit]
    exact mem_image_of_mem _ hy
  · intro i hi j hj eq
    have e : S.endpoint i = S.endpoint j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    rw [endpoint,endpoint,eq] at e
    exact Prod.ext eq (add_left_cancel e)

theorem energy_le (S : State I G) (x : I → G) (X Y : Finset G) :
    energy (freq (S.active x X ×ˢ Y) S.endpoint) ≤ energy (S.counts X Y) :=
  sum_le_sum fun d _ => Nat.pow_le_pow_left (S.fibre x X Y d) 2

end ModularGame.Many.State
