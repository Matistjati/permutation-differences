import ModularGame.Reserve.GeneratorBank
import ModularGame.Hierarchy.Main

/-!
# The multiplicity split and the temporary labels

For rounding at an integer threshold we can take the least F above
the floor L² with at least n/4 eligible occurrences. Unless the floor
already suffices, the closed interval [F,M] also carries n/4 occurrences.
-/
open Finset
noncomputable section
namespace ModularGame.Reserve

variable {G I : Type*} [DecidableEq G] {U : Finset I} {x : I → G}
  {F L M n s : ℕ}

theorem mass_split (x : I → G) (U : Finset I)
    (two : 2 ≤ L) (size : U.card = n) (cap : n ≤ L^2*M) :
    (∃ Y : Finset G, Y.card ≤ L ∧ n ≤ (∑ g ∈ Y, freq U x g)*L) ∨
    n ≤ 2*(light U x M).card := by
  let H := (U.image x).filter (fun g => M < freq U x g)
  have high (g : G) (hg : g ∈ H) : n ≤ L^2*freq U x g :=
    cap.trans (Nat.mul_le_mul_left _ (mem_filter.mp hg).2.le)
  by_cases mass : n ≤ 2*∑ g ∈ H, freq U x g
  · obtain ⟨Y,_,few,heavy⟩ := Hierarchy.frequent_subset two mass high
    exact .inl ⟨Y,few,heavy⟩
  have eq : U.filter (fun i => x i ∉ H) = light U x M := by
    ext i
    by_cases h : i ∈ U
    · simp only [H,light,mem_filter,h,mem_image_of_mem x h,true_and,not_lt]
    · simp [light,h]
  have sum : (∑ g ∈ H, freq U x g) + (light U x M).card = n := by
    rw [show (∑ g ∈ H, freq U x g) = _ from sum_card_fiberwise_eq_card_filter U H x,← eq]
    exact (card_filter_add_card_filter_not (s := U) (fun i => x i ∈ H)).trans size
  exact .inr (by omega)

def interval (U : Finset I) (x : I → G) (F M : ℕ) :=
  (light U x M).filter (fun i => F ≤ freq U x (x i))

theorem quantile (low : L^2 ≤ M) (many : n ≤ 2*(light U x M).card) :
    n ≤ 4*(light U x (L^2)).card ∨
    ∃ F, L^2 < F ∧ F ≤ M ∧ n ≤ 4*(light U x F).card ∧
      n ≤ 4*(interval U x F M).card := by
  by_cases direct : n ≤ 4*(light U x (L^2)).card
  · exact .inl direct
  have ex : ∃ f, L^2 ≤ f ∧ n ≤ 4*(light U x f).card := ⟨M,low,by omega⟩
  let f := Nat.find ex
  have good : L^2 ≤ f ∧ n ≤ 4*(light U x f).card := Nat.find_spec ex
  have le : f ≤ M := Nat.find_min' ex ⟨low,by omega⟩
  have lt : L^2 < f := lt_of_le_of_ne good.1 (by
    intro e
    rw [e] at direct
    exact direct good.2)
  have small : ¬ n ≤ 4*(light U x (f-1)).card := fun h =>
    Nat.find_min ex (show f-1 < f by omega) ⟨by omega,h⟩
  have count := card_filter_add_card_filter_not (s := light U x M)
    (fun i => f ≤ freq U x (x i))
  have sub : (light U x M).filter (fun i => ¬f ≤ freq U x (x i)) ⊆ light U x (f-1) := by
    intro i hi
    obtain ⟨mem,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp mem).1,by omega⟩
  have bound := card_le_card sub
  exact .inr ⟨f,lt,le,good.2,by unfold interval; omega⟩

theorem temporary_targets (many : n ≤ 4*(interval U x F M).card)
    (small : 4*(s*M) ≤ n) (mp : 0 < M) :
    ∃ S : Finset G, S.card = s ∧ ∀ g ∈ S, F ≤ freq U x g ∧ freq U x g ≤ M := by
  let V := interval U x F M
  have inside : V ⊆ light U x M := filter_subset _ _
  have sub : V ⊆ U := inside.trans (filter_subset _ _)
  have lo : s*M ≤ V.card := by
    change n ≤ 4*V.card at many
    omega
  have cap := freq_cap (x := x) (F := M) sub (fun i hi => (mem_filter.mp (inside hi)).2)
  obtain ⟨S,inc,sz⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_right (lo.trans cap) mp)
  refine ⟨S,sz,?_⟩
  intro g hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (inc hg)
  exact ⟨(mem_filter.mp hi).2,(mem_filter.mp (inside hi)).2⟩

end ModularGame.Reserve
