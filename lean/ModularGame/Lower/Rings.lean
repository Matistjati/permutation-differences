import ModularGame.Lower.Fixed
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Deferred revelation of a neighbor

A single directed cycle on the surviving names is represented by a
permutation fixing all other names. For a prescribed deleted name and
side, the uniform order is exactly a uniform neighbor and an independent
uniform residual order.
-/
open Finset Function
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary
variable {A : Type*} {S : Finset A} {σ τ : Equiv.Perm A} {d j u : A}

/-- The successor permutation of a circular order on S. -/
structure Circle (S : Finset A) (σ : Equiv.Perm A) : Prop where
  fixed : ∀ i ∉ S, σ i=i
  connected : ∀ P : A → Prop, (∀ i ∈ S, P i → P (σ i)) →
    ∀ i ∈ S, P i → ∀ j ∈ S, P j

theorem Circle.next (q : Circle S σ) (h : u ∈ S) : σ u ∈ S := by
  by_contra g
  exact g ((σ.injective (q.fixed _ g)).symm ▸ h)

theorem Circle.prev (q : Circle S σ) (h : u ∈ S) : σ⁻¹ u ∈ S := by
  by_contra g
  have e : σ⁻¹ u = u := (q.fixed _ g).symm.trans (σ.apply_symm_apply _)
  exact g (e.symm ▸ h)

theorem Circle.reverse (q : Circle S σ) : Circle S σ⁻¹ := by
  refine ⟨fun i hi => σ.symm_apply_eq.mpr (q.fixed i hi).symm,?_⟩
  intro P closed x hx px y hy
  by_contra no
  have inv (i : A) (hi : i ∈ S) (h : ¬ P i) : ¬ P (σ i) := by
    intro g
    exact h (by simpa using closed (σ i) (q.next hi) g)
  exact q.connected (fun i => ¬ P i) inv y hy no x hx px

theorem Circle.distinct (q : Circle S σ) (two : 1 < S.card) (h : u ∈ S) : σ u ≠ u := by
  intro e
  have all := q.connected (fun i => i=u) (fun i _ h => by rw [h,e]) u h rfl
  exact two.not_ge (card_le_one.mpr (fun x hx y hy => (all x hx).trans (all y hy).symm))

theorem Circle.oneCycle (q : Circle S σ) : σ.IsCycleOn (S : Set A) := by
  refine ⟨⟨fun _ h => q.next h,σ.injective.injOn,fun y hy => ⟨σ⁻¹ y,q.prev hy,σ.apply_symm_apply _⟩⟩,?_⟩
  intro x hx y hy
  apply q.connected (fun i => σ.SameCycle x i) _ x hx Equiv.Perm.SameCycle.rfl y hy
  rintro i _ ⟨k,e⟩
  exact ⟨k+1,by rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,e]⟩

def face (v : Bool) (σ : Equiv.Perm A) := if v then σ⁻¹ else σ
@[simp] theorem face_twice (v : Bool) (σ : Equiv.Perm A) : face v (face v σ) = σ := by
  cases v <;> simp [face]
theorem Circle.face (q : Circle S σ) (v : Bool) : Circle S (Binary.face v σ) := by
  cases v
  · exact q
  · exact q.reverse

variable [DecidableEq A]

theorem Circle.insert (q : Circle (S.erase d) τ) (hd : d ∈ S) (hj : j ∈ S.erase d) :
    Circle S (τ * Equiv.swap d j) := by
  obtain ⟨ne,jS⟩ := mem_erase.mp hj
  have fd := q.fixed d (notMem_erase _ _)
  refine ⟨?_,?_⟩
  · intro i hi
    have nd : i ≠ d := fun e => hi (e.symm ▸ hd)
    have nj : i ≠ j := fun e => hi (e.symm ▸ jS)
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne nd nj,q.fixed]
    exact fun h => hi (mem_erase.mp h).2
  · intro P closed x hx px y hy
    have cd : P d → P (τ j) := by simpa using closed d hd
    have cj : P j → P d := by simpa [fd] using closed j jS
    have desc (i : A) (hi : i ∈ S.erase d) (pi : P i) : P (τ i) := by
      by_cases e : i=j
      · exact e.symm ▸ cd (cj (e ▸ pi))
      · simpa only [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1 e]
          using closed i (mem_erase.mp hi).2 pi
    obtain ⟨z,hz,pz⟩ : ∃ z ∈ S.erase d, P z := by
      by_cases e : x=d
      · exact ⟨_,q.next hj,cd (e ▸ px)⟩
      · exact ⟨x,mem_erase.mpr ⟨e,hx⟩,px⟩
    have all := q.connected P desc z hz pz
    by_cases e : y=d
    · exact e.symm ▸ cj (all j hj)
    · exact all y (mem_erase.mpr ⟨e,hy⟩)


theorem Circle.erase (q : Circle S σ) (_hd : d ∈ S) (hj : j ∈ S.erase d) (edge : σ j=d) :
    Circle (S.erase d) (σ * Equiv.swap d j) := by
  obtain ⟨ne,jS⟩ := mem_erase.mp hj
  let τ := σ * Equiv.swap d j
  have tid : τ d=d := by simp [τ,edge]
  have tj : τ j=σ d := by simp [τ]
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases e : i=d
    · exact e.symm ▸ tid
    have x : i ∉ S := fun h => hi (mem_erase.mpr ⟨e,h⟩)
    have nj : i ≠ j := fun e => x (e.symm ▸ jS)
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne e nj,q.fixed _ x]
  · intro P closed x hx px y hy
    let Q (u : A) := P (if u=d then j else u)
    have desc (i : A) (hi : i ∈ S) (pi : Q i) : Q (σ i) := by
      by_cases e : i=j
      · subst i; simpa [Q,edge,ne] using pi
      have nd : σ i ≠ d := fun g => e (σ.injective (g.trans edge.symm))
      unfold Q at pi ⊢
      rw [ite_eq_right nd]
      by_cases eq : i=d
      · subst i
        rw [ite_eq_left rfl] at pi
        rw [← tj]
        exact closed _ hj pi
      · rw [ite_eq_right eq] at pi
        simpa only [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne eq e]
          using closed i (mem_erase.mpr ⟨eq,hi⟩) pi
    have all := q.connected Q desc x (mem_erase.mp hx).2 (by simpa [Q,(mem_erase.mp hx).1] using px)
    simpa [Q,(mem_erase.mp hy).1] using all y (mem_erase.mp hy).2

def neighbor (v : Bool) (d : A) (σ : Equiv.Perm A) := (face v σ)⁻¹ d
def cut (v : Bool) (d : A) (σ : Equiv.Perm A) :=
  face v (face v σ * Equiv.swap d (neighbor v d σ))
def paste (v : Bool) (d j : A) (τ : Equiv.Perm A) :=
  face v (face v τ * Equiv.swap d j)

theorem Circle.neighbor (q : Circle S σ) (two : 1 < S.card) (hd : d ∈ S) (v : Bool) :
    Binary.neighbor v d σ ∈ S.erase d :=
  mem_erase.mpr ⟨(q.face v).reverse.distinct two hd,(q.face v).prev hd⟩

theorem Circle.cut (q : Circle S σ) (two : 1 < S.card) (hd : d ∈ S) (v : Bool) :
    Circle (S.erase d) (Binary.cut v d σ) :=
  ((q.face v).erase hd (q.neighbor two hd v) ((Binary.face v σ).apply_symm_apply _)).face v

theorem Circle.paste (q : Circle (S.erase d) τ) (hd : d ∈ S) (hj : j ∈ S.erase d) (v : Bool) :
    Circle S (Binary.paste v d j τ) := ((q.face v).insert hd hj).face v

theorem neighbor_paste (q : Circle (S.erase d) τ) (v : Bool) (j : A) :
    neighbor v d (paste v d j τ) = j := by
  have e := (q.face v).fixed _ (notMem_erase d S)
  rw [neighbor,paste,face_twice]
  exact (face v τ * Equiv.swap d j).symm_apply_eq.mpr (by simp [e])

theorem cut_paste (q : Circle (S.erase d) τ) (v : Bool) (j : A) :
    cut v d (paste v d j τ) = τ := by
  rw [cut,neighbor_paste q,paste,face_twice,mul_assoc,Equiv.swap_mul_self,mul_one,face_twice]

theorem paste_cut (v : Bool) (d : A) (σ : Equiv.Perm A) :
    paste v d (neighbor v d σ) (cut v d σ) = σ := by
  rw [paste,cut,face_twice,mul_assoc,Equiv.swap_mul_self,mul_one,face_twice]


variable [Fintype A]

open scoped Classical
def orders (S : Finset A) : Finset (Equiv.Perm A) := univ.filter (Circle S)

theorem mem_orders : σ ∈ orders S ↔ Circle S σ := by classical simp [orders]

theorem orders_nonempty (S : Finset A) : (orders S).Nonempty := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,mem_orders.mpr ⟨fun _ _ => rfl,by simp⟩⟩
  | @insert d S h ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · refine ⟨1,mem_orders.mpr ⟨fun _ _ => rfl,?_⟩⟩
      simp
    · obtain ⟨τ,q⟩ := ih
      have del : (insert d S).erase d = S := erase_insert h
      have sub : Circle ((insert d S).erase d) τ := by rwa [del,← mem_orders]
      exact ⟨_,mem_orders.mpr (sub.insert (mem_insert_self _ _) (by rwa [del] : j ∈ _))⟩

theorem reveal (two : 1 < S.card) (hd : d ∈ S) (v : Bool) (C : Equiv.Perm A → ℝ) :
    (𝔼 σ ∈ orders S, C σ) =
    𝔼 j ∈ S.erase d, 𝔼 τ ∈ orders (S.erase d), C (paste v d j τ) := by
  rw [← expect_product']
  symm
  refine expect_nbij' (fun p => paste v d p.1 p.2)
    (fun σ => (neighbor v d σ,cut v d σ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hj,hτ⟩ := mem_product.mp hp
    exact mem_orders.mpr ((mem_orders.mp hτ).paste hd hj v)
  · intro σ hσ
    have q := mem_orders.mp hσ
    exact mem_product.mpr ⟨q.neighbor two hd v,mem_orders.mpr (q.cut two hd v)⟩
  · intro p hp
    have q := mem_orders.mp (mem_product.mp hp).2
    exact Prod.ext (neighbor_paste q v p.1) (cut_paste q v p.1)
  · exact fun σ _ => paste_cut v d σ
  · exact fun _ _ => rfl

theorem neighbor_mean (two : 1 < S.card) (hd : d ∈ S) (v : Bool) (f : A → ℝ) :
    (𝔼 σ ∈ orders S, f (neighbor v d σ)) = 𝔼 j ∈ S.erase d, f j := by
  rw [reveal two hd v]
  refine expect_congr rfl fun j _ => ?_
  refine (expect_congr rfl ?_).trans (expect_const (orders_nonempty (S.erase d)) (f j))
  exact fun τ h => congrArg f (neighbor_paste (mem_orders.mp h) v j)

end ModularGame.Lower.Binary
