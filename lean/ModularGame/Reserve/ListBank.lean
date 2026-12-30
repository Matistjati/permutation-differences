import ModularGame.Reserve.Allocation
import ModularGame.Reserve.Lists
import ModularGame.Long.Lists

/-!
# List reserves and the exceptional coset

The assumptions and bounds refer to the original input. Each list may
be shortened independently, including after other lists have been spent.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve
open Long.ListWalk

variable {G H I J : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq I]
  {x : I → G} {r : I → H} {U A : Finset I} {T : Finset J} {k : J → ℕ}
  {l : ℕ → I} {P : J → Finset I} {K : AddSubgroup G} {a : G} {m : ℕ}

def ForList (r : I → H) (k : J → ℕ) (j : J) (V : Finset I) : Prop :=
  ∃ l, ListOK r V (k j) l

def ListBank (r : I → H) (U : Finset I) (T : Finset J) (k : J → ℕ)
    (A : Finset I) (P : J → Finset I) : Prop :=
  Allocation U T k (ForList r k) A P

omit [DecidableEq I] in
theorem ListOK.shorten {s : ℕ} (ok : ListOK r A m l) (le : s ≤ m) :
    ListOK r A s l :=
  ⟨fun i hi => ok.mem i (hi.trans_le le),
   fun i hi j hj => ok.noReuse i (hi.trans_le le) j (hj.trans_le le),
   fun i hi j hj => ok.distinct i (hi.trans le) j (hj.trans le)⟩

omit [DecidableEq I] in
theorem pos_offset (φ : G →+ H) (c : H) (x : I → G) (l : ℕ → I) (i : ℕ) :
    pos (fun u => φ (x u) - c) l i = offset φ c (x ∘ l) i := by
  induction i with
  | zero => rw [pos_zero,offset]
  | succ i ih => rw [pos_next,offset,ih,Function.comp_apply]

omit [DecidableEq I] in
theorem ListOK.offsets {φ : G →+ H} {c : H} {s : ℕ}
    (ok : ListOK (fun u => φ (x u) - c) A m l) (le : s ≤ m) :
    Function.Injective (fun i : Fin (s+1) => offset φ c (x ∘ l) i.val) := by
  intro i j h
  apply Fin.ext
  apply ok.distinct i.val (by omega) j.val (by omega)
  rw [pos_offset,pos_offset]
  exact h

theorem ListBank.draw [Nonempty I] {F : Finset J} {s : ℕ}
    (a : ListBank r U T k A P) (sub : F ⊆ T) (long : ∀ j ∈ F, s ≤ k j) :
    ∃ L : J → ℕ → I, (∀ j ∈ F, ListOK r (P j) s (L j)) ∧
      (∀ j ∈ F, (range s).image (L j) ⊆ A) ∧
      ∀ j ∈ F, ∀ t ∈ F, j ≠ t → Disjoint ((range s).image (L j)) ((range s).image (L t)) := by
  classical
  have pick (j : J) : ∃ l, j ∈ F → ListOK r (P j) s l := by
    by_cases h : j ∈ F
    · obtain ⟨l,ok⟩ := (a.part j (sub h)).2.2
      exact ⟨l,fun _ => ok.shorten (long _ h)⟩
    exact ⟨fun _ => Classical.arbitrary I,fun hit => (h hit).elim⟩
  choose L laws using pick
  exact ⟨L,laws,fun j hj => (laws _ hj).subset.trans (a.part _ (sub hj)).1,
    fun j hj t ht ne => (a.apart j (sub hj) t (sub ht) ne).mono
      (laws j hj).subset (laws t ht).subset⟩

variable [Nonempty I]

theorem assemble_lists [Finite H] (r : I → H) (U : Finset I) (T : Finset J) (k : J → ℕ) :
    (∃ A P, ListBank r U T k A P) ∨
    ∃ j ∈ T, ∃ Z : AddSubgroup H, Nat.card Z ≤ k j ∧
      ∃ V ⊆ U, U.card ≤ V.card + (∑ t ∈ T, k t) + 2*k j*k j ∧ ∀ i ∈ V, r i ∈ Z := by
  classical
  rcases allocate U T k (ForList r k) with bank | ⟨j,hj,V,sub,loss,none⟩
  · exact .inl bank
  rcases lists_or_concentrated r V (k j) with ⟨l,ok⟩|⟨Z,sz,W,inc,miss,keep⟩
  · have all : ListOK r ((range (k j)).image l) (k j) l :=
      ⟨fun i hi => mem_image_of_mem l (mem_range.mpr hi),ok.noReuse,ok.distinct⟩
    exact (none _ ok.subset ok.size.le ⟨l,all⟩).elim
  exact .inr ⟨j,hj,Z,sz,W,inc.trans sub,by omega,keep⟩

def residue (K : AddSubgroup G) (a : G) (x : I → G) (i : I) :=
  QuotientAddGroup.mk' K (x i) - QuotientAddGroup.mk' K a

theorem prepare_lists [Finite G] (K : AddSubgroup G) (a : G) (x : I → G) (U : Finset I)
    (T : Finset J) (k : J → ℕ) :
    (∃ A P, ListBank (residue K a x) U T k A P) ∨
    ∃ j ∈ T, ∃ L : AddSubgroup G, K ≤ L ∧ Nat.card L ≤ Nat.card K * k j ∧
      ∃ V ⊆ U, U.card ≤ V.card + (∑ t ∈ T, k t) + 2*k j*k j ∧
        ∀ i ∈ V, x i-a ∈ L := by
  rcases assemble_lists (residue K a x) U T k with
    ok|⟨j,hj,Z,sz,V,sub,loss,keep⟩
  · exact .inl ok
  refine .inr ⟨j,hj,inverse K Z,le_inverse K Z,?_,V,sub,loss,?_⟩
  · rw [inverse_card]
    exact Nat.mul_le_mul_left _ sz
  · intro i hi
    change QuotientAddGroup.mk' K (x i-a) ∈ Z
    rw [map_sub]
    exact keep i hi

end ModularGame.Reserve
