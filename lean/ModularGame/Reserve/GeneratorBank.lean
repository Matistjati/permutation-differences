import ModularGame.Reserve.Allocation
import ModularGame.Reserve.Generators
import ModularGame.Reserve.Lists
import ModularGame.InitialReserve

/-!
# Disjoint reserves of generators

At most R occurrences have been used by earlier blocks. Among the
remaining occurrences, at most M A have a value available fewer than A
times. The input's light mass pays for both losses. If any block fails,
we return a small coset, many distinct eligible values inside it,
and a proof that every original high-multiplicity value belongs to it.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Flow

variable {G I J : Type*} [DecidableEq G]
  {U V W : Finset I} {x : I → G} {F d e A R M w : ℕ}

def light (U : Finset I) (x : I → G) (F : ℕ) :=
  U.filter (fun i => freq U x (x i) ≤ F)

omit [DecidableEq G] in
theorem loss_filter (sub : V ⊆ U) (loss : U.card ≤ V.card + e)
    (p : I → Prop) [DecidablePred p] :
    (U.filter p).card ≤ (V.filter p).card + e := by
  have le := card_le_card (filter_subset_filter (fun i => ¬p i) sub)
  have su := card_filter_add_card_filter_not (s := U) p
  have sv := card_filter_add_card_filter_not (s := V) p
  omega

theorem freq_cap (sub : V ⊆ U) (small : ∀ i ∈ V, freq U x (x i) ≤ F) :
    V.card ≤ (V.image x).card * F := by
  have cost (a : G) (ha : a ∈ V.image x) : freq V x a ≤ F := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (freq_mono sub x _).trans (small i hi)
  have total := sum_le_sum cost
  unfold freq at total
  rwa [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun i hi =>
    mem_image_of_mem x hi),sum_const,smul_eq_mul] at total

theorem many_labels (sub : V ⊆ U) (loss : U.card ≤ V.card + e)
    (fp : 0 < F) (mass : d*F + e ≤ (light U x F).card) : d ≤ (V.image x).card := by
  let p (i : I) := freq U x (x i) ≤ F
  have h := mass.trans (loss_filter sub loss p)
  have sz := Nat.le_of_add_le_add_right h
  have cap := freq_cap ((filter_subset p V).trans sub)
    (x := x) (F := F) (fun _ hi => (mem_filter.mp hi).2)
  exact (Nat.le_of_mul_le_mul_right (sz.trans cap) fp).trans
    (card_le_card (image_mono _ (filter_subset _ _)))

theorem common_count (sub : V ⊆ U) (loss : U.card ≤ V.card + R)
    (support : (U.image x).card ≤ M)
    (fp : 0 < F) (mass : d*F + (R+M*A) ≤ (light U x F).card) :
    d ≤ (common V x A).card := by
  let C := common V x A
  let W := V.filter (fun i => x i ∈ C)
  have sub' : W ⊆ V := filter_subset _ _
  have small := rare_count support sub A
  have total := card_filter_add_card_filter_not (s := V) (fun i => x i ∈ C)
  have le : U.card ≤ W.card + (R+M*A) := by
    unfold W C at *
    omega
  refine (many_labels (sub'.trans sub) le fp mass).trans (card_le_card ?_)
  intro g hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  exact (mem_filter.mp hi).2

theorem in_common (sub : V ⊆ U) (loss : U.card ≤ V.card + R) (ap : 0 < A)
    {g : G} (many : A+R ≤ freq U x g) : g ∈ common V x A := by
  have h : freq U x g ≤ freq V x g + R := loss_filter sub loss (fun i => x i = g)
  have b : A ≤ freq V x g := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (ap.trans_le b)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩,b⟩

variable [AddCommGroup G] [Fintype G] [DecidableEq I]

structure GenBlock (x : I → G) (d M A w : ℕ) (B : Finset I) (D : Finset G) : Prop where
  live : D.Nonempty
  short : D.card ≤ w
  copies : ∀ g ∈ D, A ≤ freq B x g
  seed : d ≤ (ball D w).card
  large : M ≤ (reach D).card

def GeneratorBank (x : I → G) (U : Finset I) (T : Finset J)
    (d M A w : ℕ) (W : Finset I) (P : J → Finset I) : Prop :=
  Allocation U T (fun _ => w*A) (fun _ B => ∃ D, GenBlock x d M A w B D) W P

def Concentration (x : I → G) (U : Finset I) (d M A R : ℕ) (a : G) (K : AddSubgroup G) :=
  Nat.card K < M ∧ (∀ g, A+R ≤ freq U x g → g-a ∈ K) ∧
  ∃ V ⊆ U, U.card ≤ V.card + (R+M*A) ∧ d ≤ (V.image x).card ∧
    ∀ i ∈ V, x i-a ∈ K

theorem prepare_generators (T : Finset J) (big : Fintype.card G < 2^w)
    (support : (U.image x).card ≤ M)
    (ap : 0 < A) (dp : 0 < d) (fp : 0 < F)
    (budget : T.card * (w*A) ≤ R)
    (mass : d*F + (R+M*A) ≤ (light U x F).card) :
    (∃ W P, GeneratorBank x U T d M A w W P) ∨
    ∃ a K, Concentration x U d M A R a K := by
  classical
  rcases allocate U T (fun _ => w*A) (fun _ B => ∃ D, GenBlock x d M A w B D)
    with bank|⟨j,hj,V,sub,loss,none⟩
  · exact .inl bank
  rw [sum_const,smul_eq_mul] at loss
  have loss' : U.card ≤ V.card + R := loss.trans (Nat.add_le_add_left budget _)
  let C := common V x A
  have many : d ≤ C.card := common_count sub loss' support fp mass
  obtain ⟨a,ha⟩ := card_pos.mp (dp.trans_le many)
  obtain ⟨D,hd,mem,short,seed,gen,_⟩ := generators ha big
  by_cases large : M ≤ (reach D).card
  · have avail (g : G) (hg : g ∈ D) : A ≤ Few.amount x V g := (mem_filter.mp (hd hg)).2
    obtain ⟨B,hB,sz,copies⟩ := Few.baseline avail
    have cap : B.card ≤ w*A := sz.trans_le (Nat.mul_le_mul_right _ short)
    exact (none B (hB.trans (filter_subset _ _)) cap
      ⟨D,⟨⟨a,mem⟩,short,copies,many.trans seed,large⟩⟩).elim
  let W := V.filter (fun i => x i ∈ C)
  refine .inr ⟨a,group D,?_,?_,W,(filter_subset _ _).trans sub,?_,?_,?_⟩
  · rw [group_card]
    exact lt_of_not_ge large
  · exact fun g cnt => gen g (in_common sub loss' ap cnt)
  · have total := card_filter_add_card_filter_not (s := V) (fun i => x i ∈ C)
    have small := rare_count support sub A
    unfold W C at *
    omega
  · refine many.trans (card_le_card ?_)
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hg).1
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hg⟩)
  · exact fun _ hi => gen _ (mem_filter.mp hi).2

end ModularGame.Reserve
