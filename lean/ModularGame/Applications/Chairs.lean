import ModularGame.Outputs.Universal
import ModularGame.Abelian

/-!
# Chair rows and prescribed differences

An input occurrence i starts at p i and ends at q i. The row indexed
by starting positions is legal when it uses exactly the prescribed
occurrences and moving by its entries permutes the positions. All
definitions are over finite abelian groups. Take G = ZMod n for chairs.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Chairs
open Support Reserve Outputs Adaptive

variable {G I : Type*} [AddCommGroup G] {x : I → G}

/-- Each occurrence is used once, and each chair receives one occupant. -/
def Legal (x : I → G) (d : G → G) :=
  (∃ p : I ≃ G, ∀ i, d (p i) = x i) ∧ Function.Bijective (fun g => g + d g)

/-- A record per occurrence gives the two positions and the displacement
at the original chair. The positions are ordered as in equation (1). -/
abbrev Arrangement (I G : Type*) := Pair I G × (G → G)

def place (x : I → G) (z : Pair I G) : Arrangement I G :=
  let p := z.2.trans (Equiv.neg G)
  ((p,z.1),fun g => x (p.symm g))

def Realizes (x : I → G) (v : Arrangement I G) :=
  (∀ i, v.1.2 i - v.1.1 i = x i) ∧ (∀ i, v.2 (v.1.1 i) = x i) ∧ Legal x v.2

theorem legal {p q : I ≃ G} {d : G → G} (diff : ∀ i, q i - p i = x i)
    (listed : ∀ i, d (p i) = x i) : Legal x d := by
  refine ⟨⟨p,listed⟩,?_⟩
  have eq : (fun g => g + d g) = (p.symm.trans q : G → G) := by
    funext g
    obtain ⟨i,rfl⟩ := p.surjective g
    simp [listed,← diff]
  rw [eq]
  exact (p.symm.trans q).bijective

theorem realizes {z : Pair I G} (sum : ∀ i, x i = z.1 i + z.2 i) :
    Realizes x (place x z) := by
  have diff (i : I) : (place x z).1.2 i - (place x z).1.1 i = x i := by
    change z.1 i - -z.2 i = x i
    rw [sub_neg_eq_add,← sum]
  have listed (i : I) : (place x z).2 ((place x z).1.1 i) = x i := by
    simp [place]
  exact ⟨diff,listed,legal diff listed⟩

theorem difference_iff_row (x : I → G) :
    (∃ p q : I ≃ G, ∀ i, q i - p i = x i) ↔ ∃ d, Legal x d := by
  constructor
  · rintro ⟨p,q,diff⟩
    exact ⟨fun g => x (p.symm g),legal diff (fun i => by simp)⟩
  rintro ⟨d,⟨p,listed⟩,moves⟩
  refine ⟨p,p.trans (Equiv.ofBijective _ moves),fun i => ?_⟩
  change p i + d (p i) - p i = x i
  rw [add_sub_cancel_left,listed]

variable [Fintype I] [Fintype G]

theorem criterion (size : Fintype.card I = Fintype.card G) (x : I → G) :
    (∃ d, Legal x d) ↔ ∑ i, x i = 0 := by
  constructor
  · rw [← difference_iff_row]
    rintro ⟨p,q,h⟩
    rw [sum_congr rfl (fun i _ => (h i).symm),sum_sub_distrib]
    exact sub_eq_zero.mpr ((q.sum_comp id).trans (p.sum_comp id).symm)
  intro h
  obtain ⟨a,b,sum⟩ := (hall size x).mpr h
  exact ⟨_,(realizes (z:=(a,b)) sum).2.2⟩

theorem cyclic {n : ℕ} [NeZero n] (x : Fin n → ZMod n) :
    (∃ d, Legal x d) ↔ ∑ i, x i = 0 :=
  criterion (by rw [Fintype.card_fin,ZMod.card]) x

/-- In particular, repeated displacements get the prescribed multiplicities. -/
theorem multiplicity [DecidableEq G] {d : G → G} (ok : Legal x d) (a : G) :
    (univ.filter fun g => d g = a).card = (univ.filter fun i => x i = a).card := by
  obtain ⟨p,h⟩ := ok.1
  have eq := p.sum_comp (fun g => if d g = a then (1:ℕ) else 0)
  simpa only [h,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using eq.symm

variable [DecidableEq G] [DecidableEq I]

/-- The deterministic schedule with the prescribed differences and the
chair row. The additional charge counts one final record per occurrence. -/
theorem deterministic (size : Fintype.card I = Fintype.card G) (x : I → G)
    (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    ∃ (L : ℕ) (N : Matching I G) (z : ℕ) (v : Arrangement I G),
      CubeScale n L ∧ Assembly.Build (Blend.blender size x L) N z ∧
      z + Fintype.card I ≤ fastBudget n L + n ∧ Realizes x v ∧
      ∀ i ∈ N.used, v.1.1 i = N.src i ∧ v.1.2 i = N.dest x i := by
  obtain ⟨L,N,z,scale,trace,work,a,b,sum,actual⟩ := fast_abelian size x zero
  refine ⟨L,N,z,place x (a,b),scale,trace,Nat.add_le_add work size.le,realizes sum,?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := actual i hi
  exact ⟨show -b i = N.src i by rw [hb,neg_neg],ha⟩

end ModularGame.Chairs

namespace ModularGame.Outputs
open Support

variable {A B : Type*} {P : A → Prop} {Q : B → Prop} {p : ℝ} {μ : (A → ℝ) → ℝ}
  {paid : ℕ → ℝ} {E : Kernel A} {b : ℝ}

/-- The output transformation is deterministic and uses the same law. -/
def transform (f : A → B) (E : Kernel A) : Kernel B := fun t u => E t (u ∘ f)

theorem transformed (f : A → B) (ok : ∀ a, P a → Q (f a)) (h : Moment P p μ) :
    Moment Q p (fun u => μ (u ∘ f)) where
  constant := h.constant
  mono := fun le => h.mono (fun a ha => le (f a) (ok a ha))
  plus := fun u v => h.plus (u ∘ f) (v ∘ f)
  scale := fun c u => h.scale c (u ∘ f)
  tends := by
    intro u v lim
    exact h.tends (u:=fun t => u t ∘ f) (v:=v ∘ f) (fun a ha => lim (f a) (ok a ha))

theorem Finishes.transform (h : Finishes P E paid b) (f : A → B) (ok : ∀ a, P a → Q (f a))
    (c : ℝ) : Finishes Q (Outputs.transform f E) (fun t => paid t+c) (b+c) := by
  obtain ⟨⟨q,law,one⟩,⟨μ,valid,limit⟩,cost,tends,cap⟩ := h
  exact ⟨⟨q,fun t => ⟨transformed f ok (law t).1,(law t).2⟩,one⟩,
    ⟨_,transformed f ok valid,fun u => limit (u ∘ f)⟩,
    cost+c,tends.add_const c,add_le_add cap le_rfl⟩

end ModularGame.Outputs

namespace ModularGame.Chairs
open Support Reserve Outputs Adaptive

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G}
  {P : Algorithm I G} {M : Machine I G} {B : ℝ}

/-- The process exists. Every lawful choice of its report, computed law
and cost has the required bound and chair output. The same test law is
pushed forward at each cutoff. The added charge is one record per index. -/
def Constructs (x : I → G) (P : Algorithm I G) (M : Machine I G) (B : ℝ) :=
  (∃ r E paid, M r E paid) ∧
  ∀ r E paid, M r E paid →
    Finishes (fun v => Realizes x v ∧ ∃ z, Emits P r z ∧ place x z = v)
      (transform (place x) E) (fun t => paid t + (Fintype.card I:ℝ)) (B + Fintype.card I)

omit [DecidableEq G] [Fintype G] [DecidableEq I] in
theorem constructs (some : Successful x P M B)
    (all : ∀ {r E paid}, M r E paid → Accurate x P B r E paid) : Constructs x P M B := by
  obtain ⟨r,E,paid,run,_⟩ := some
  refine ⟨⟨r,E,paid,run⟩,?_⟩
  intro r E paid run
  have finishes := (all run).2.2.2.2.1
  apply finishes.transform (place x)
  exact fun z hz => ⟨realizes hz.2,z,hz.1,rfl⟩

theorem uniform (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    Constructs x (Fifth x w (w^200)) (fifthTree x w (w^200)) (2*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5201) :=
  constructs (fifth_law size zero) (every_fifth size x)

theorem adaptive (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0) :
    let n := Fintype.card G
    let w := scaleLog n
    Constructs x (select x w (rounded n) (Fifth x w (w^200))) (selected x w (w^200))
      (2*n*paperRate x*(w:ℝ)^5201) :=
  constructs (adaptive_law size zero) (every_adaptive size x)

theorem chairgame {n : ℕ} [NeZero n] {x : Fin n → ZMod n} (zero : ∑ i, x i = 0) :
    let w := scaleLog n
    Constructs x (select x w (rounded n) (Fifth x w (w^200))) (selected x w (w^200))
      (2*n*paperRate x*(w:ℝ)^5201) := by
  simpa only [ZMod.card] using adaptive (by rw [Fintype.card_fin,ZMod.card]) zero

end ModularGame.Chairs
