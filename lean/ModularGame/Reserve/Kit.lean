import ModularGame.Reserve.Stage
import ModularGame.Reserve.Exceptions
import ModularGame.Reserve.Pools

/-!
# Choosing the middle blocks and the endpoint populations

All choices here precede sampling. A wide set of distinct values allows
short walks, a large subgroup gives generator blocks, and otherwise
we use disjoint lists with distinct partial sums in a quotient. The
only remaining alternative is a proper coset with few outliers.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve

structure Kit (I : Type*) where
  pop : Finset I
  last : Finset I
  store : Finset I
  kind : Pattern
  blocks : Idx → Finset I

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {n T w Λ L M F : ℕ} {S : Finset G} {x : I → G} {U X Z V A : Finset I} {k : Kit I}

def Kit.ids (k : Kit I) (F L w Λ : ℕ) := Pattern.ids F L w Λ k.kind

def Kit.mark (k : Kit I) (X : Finset I) := k.store ∪ X ∪ k.last

inductive Contents (x : I → G) (U : Finset I) (S : Finset G)
    (n M F L w Λ : ℕ) (k : Kit I) : Prop
  | short (draw : M ≤ k.pop.card) : Contents x U S n M F L w Λ k
  | flow (draw : seed n F ≤ k.pop.card) (count : k.last.card = poolSize F L w)
      (serial : k.kind = .serial)
      (bank : GeneratorBank x U (Pattern.row L Λ) (8*seed n F) M (blockSize F L w) w
        k.store k.blocks) : Contents x U S n M F L w Λ k
  | lists (draw : seed n F ≤ k.pop.card) (count : k.last.card = poolSize F L w)
      (dyadic : k.kind = .dyadic)
      (a : G) (K : AddSubgroup G) (V : Finset I)
      (sub : V ⊆ U) (loss : U.card ≤ V.card + 2*(M*blockSize F L w))
      (first : k.pop ⊆ V) (incl : ∀ i ∈ V, x i-a ∈ K) (targets : ∀ g ∈ S, g-a ∈ K)
      (bank : ListBank (residue K a x) U (table F L w) (listLength F L) k.store k.blocks) :
      Contents x U S n M F L w Λ k

structure Packed (x : I → G) (U : Finset I) (S : Finset G)
    (n M F L w Λ : ℕ) (k : Kit I) : Prop where
  pop : k.pop ⊆ U
  last : k.last ⊆ U
  store : k.store ⊆ U
  clean : Disjoint k.pop k.last
  clear : Disjoint k.store (k.pop ∪ k.last)
  distinct : Set.InjOn x ↑(k.pop ∪ k.last)
  inside : ∀ j ∈ k.ids F L w Λ, k.blocks j ⊆ k.store
  apart : ∀ j ∈ k.ids F L w Λ, ∀ i ∈ k.ids F L w Λ, j ≠ i →
    Disjoint (k.blocks j) (k.blocks i)
  cap : k.store.card ≤ genFee F L w Λ
  start : 16*poolSize F L w ≤ k.pop.card
  stop : k.last.card ≤ poolSize F L w
  choice : Contents x U S n M F L w Λ k

def Concentrated (x : I → G) (U : Finset I) (S : Finset G) (L F w Λ : ℕ) :=
  ∃ (a : G) (K : AddSubgroup G), K ≠ ⊤ ∧ (∀ g ∈ S, g-a ∈ K) ∧
    ∃ V ⊆ U, U.card ≤ V.card + 2*genFee F L w Λ ∧ ∀ i ∈ V, x i-a ∈ K

namespace Size
variable (h : Size n T w Λ L M F)
include h

theorem pool_seed : 16*poolSize F L w ≤ seed n F := by
  have := h.pool_le
  have := h.wide_seed
  have lim : 4096 ≤ Λ^46 := (by have := Nat.pow_le_pow_left h.large 2; omega : 4096 ≤ Λ^2).trans
    (Nat.pow_le_pow_right h.pos (by decide))
  have := Nat.mul_le_mul_left (genFee F L w Λ) lim
  have := h.gen_room
  omega

theorem pool_cut : 16*poolSize F L w ≤ M := by
  have := h.pool_le
  have := h.gen_le
  have := h.lower
  omega

theorem short_kit (many : M ≤ (U.image x).card) (S : Finset G) :
    ∃ k, Packed x U S n M F L w Λ k := by
  obtain ⟨X,sub,inj,sz⟩ := distinct_subset many
  refine ⟨⟨X,∅,∅,.serial,fun _ => ∅⟩,sub,empty_subset _,empty_subset _,disjoint_empty_right _,
    disjoint_empty_left _,?_,fun _ _ => Subset.refl _,fun _ _ _ _ _ => disjoint_empty_left _,
    Nat.zero_le _,h.pool_cut.trans sz.ge,Nat.zero_le _,.short sz.ge⟩
  simpa only [union_empty] using inj

theorem flow_kit (many : 8*seed n F ≤ (U.image x).card) (S : Finset G) {P : Idx → Finset I}
    (bank : GeneratorBank x U (Pattern.row L Λ) (8*seed n F) M (blockSize F L w) w A P) :
    ∃ k, Packed x U S n M F L w Λ k := by
  have bound : A.card ≤ genFee F L w Λ := by
    have := bank.cap
    rwa [sum_const,smul_eq_mul,Pattern.row_size] at this
  have enough : seed n F + poolSize F L w + A.card ≤ (U.image x).card :=
    (Nat.add_le_add_left bound _).trans (h.x_room.trans many)
  obtain ⟨X,Z,p⟩ := populations x U A (seed n F) (poolSize F L w) enough
  exact ⟨⟨X,Z,A,.serial,P⟩,p.starts.trans sdiff_subset,p.last.trans sdiff_subset,
    bank.subset,p.apart,(p.reserve bank.subset).2.1,p.unique,
    fun j hj => (bank.part j hj).1,bank.apart,bound,h.pool_seed.trans p.population.ge,
    p.endSize.le,.flow p.population.ge p.endSize rfl bank⟩

theorem list_kit (many : 8*seed n F ≤ (V.image x).card) (sub : V ⊆ U)
    (loss : U.card ≤ V.card + (genFee F L w Λ + M*blockSize F L w))
    {a : G} {K : AddSubgroup G} (inside : ∀ i ∈ V, x i-a ∈ K) (targets : ∀ g ∈ S, g-a ∈ K)
    {P : Idx → Finset I}
    (bank : ListBank (residue K a x) U (table F L w) (listLength F L) A P) :
    ∃ k, Packed x U S n M F L w Λ k := by
  have bound : A.card ≤ genFee F L w Λ := bank.cap.trans (h.table_size.trans h.list_le)
  have enough : seed n F + poolSize F L w + A.card ≤ (V.image x).card :=
    (Nat.add_le_add_left bound _).trans (h.x_room.trans many)
  obtain ⟨X,Z,p⟩ := populations x V A (seed n F) (poolSize F L w) enough
  have clear : Disjoint A (X ∪ Z) :=
    disjoint_left.mpr fun _ inA h => (mem_sdiff.mp ((union_subset p.starts p.last) h)).2 inA
  have first := p.starts.trans sdiff_subset
  have out := h.fee_a
  exact ⟨⟨X,Z,A,.dyadic,P⟩,first.trans sub,(p.last.trans sdiff_subset).trans sub,bank.subset,
    p.apart,clear,p.unique,fun j hj => (bank.part j hj).1,bank.apart,bound,
    h.pool_seed.trans p.population.ge,p.endSize.le,
    .lists p.population.ge p.endSize rfl a K V sub (by omega) first inside targets bank⟩

theorem kits [Nonempty I] (size : Fintype.card G = n)
    (many : n ≤ 4*(light U x F).card) (high : ∀ g ∈ S, F ≤ freq U x g) :
    (∃ k, Packed x U S n M F L w Λ k) ∨ Concentrated x U S L F w Λ := by
  by_cases wide : M ≤ (U.image x).card
  · exact .inl (h.short_kit wide S)
  have mass := h.light_mass many
  have large := size.trans_lt h.big
  have pay : (Pattern.row L Λ).card * (w*blockSize F L w) ≤ genFee F L w Λ := by
    rw [Pattern.row_size]; exact le_rfl
  rcases prepare_generators (Pattern.row L Λ) large (lt_of_not_ge wide).le h.a_pos
    (Nat.mul_pos (by decide : 0 < 8) h.seed_pos) h.fp pay mass with
    ⟨A,P,bank⟩|⟨a,K,small,keep,V,sub,loss,labels,incl⟩
  · have card : 8*seed n F ≤ (U.image x).card :=
      many_labels (e:=0) (Subset.refl U) (le_refl _) h.fp
        (by simpa only [add_zero] using
          (Nat.le_add_right (8*seed n F*F) (genFee F L w Λ+M*blockSize F L w)).trans mass)
    exact .inl (h.flow_kit card S bank)
  have targets (g : G) (hg : g ∈ S) := keep g (h.gen_small.trans (high g hg))
  rcases prepare_lists K a x U (table F L w) (listLength F L) with
    ⟨A,P,bank⟩|⟨j,hj,H,inc,sz,W,inside,left,all⟩
  · exact .inl (h.list_kit labels sub loss incl targets bank)
  have lim := h.at_cap hj
  have proper : H ≠ ⊤ := by
    have top := sz.trans_lt ((Nat.mul_le_mul small.le lim).trans_lt h.proper)
    intro eq
    rw [eq,AddSubgroup.card_top,Nat.card_eq_fintype_card,size] at top
    exact (lt_irrefl _ top)
  have quad := Nat.mul_le_mul (Nat.mul_le_mul_left 2 lim) lim
  have leftCost := h.table_size.trans h.list_le
  have rightCost := quad.trans h.ignored
  exact .inr ⟨a,H,proper,fun g hg => inc (targets g hg),W,inside,by omega,all⟩

end Size

theorem Packed.marked (p : Packed x U S n M F L w Λ k)
    (sample : X ⊆ k.pop) (size : X.card = poolSize F L w) (h : Size n T w Λ L M F) :
    k.mark X ⊆ U ∧ (k.mark X).card ≤ 2*genFee F L w Λ := by
  refine ⟨union_subset (union_subset p.store (sample.trans p.pop)) p.last,?_⟩
  have := card_union_le (k.store ∪ X) k.last
  have := card_union_le k.store X
  have := h.pool_le
  have := p.cap
  have := p.stop
  unfold Kit.mark
  omega

end ModularGame.Reserve
