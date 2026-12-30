import ModularGame.Lower.Start

/-!
# Sampling a uniformly shuffled order

Independent uniform sampling without replacement from the pending
indices has the same expectation as the shorter-orientation plan. The
identity is exact, up to and including the last forced slot.
-/
open Finset ModularGame.Matching Function
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary

variable {I A G : Type*} [DecidableEq I] {S : Finset I} {k : ℕ}

def shuffle : ℕ → Finset I → (List I → ℝ) → ℝ
  | 0,_,f => f []
  | k+1,S,f => 𝔼 i ∈ S, shuffle k (S.erase i) (fun L => f (i::L))

theorem shuffle_mono (size : k ≤ S.card) {f g : List I → ℝ}
    (le : ∀ L, L.length=k → L.Nodup → (∀ i ∈ L, i ∈ S) → f L ≤ g L) :
    shuffle k S f ≤ shuffle k S g := by
  induction k generalizing S f g with
  | zero => exact le [] rfl .nil (by simp)
  | succ k ih =>
    rw [shuffle,shuffle]
    refine expect_le_expect (fun i hi => ih (by rw [card_erase_of_mem hi]; omega) ?_)
    intro L len nd sub
    apply le
    · simp [len]
    · exact List.nodup_cons.mpr ⟨fun h => notMem_erase i S (sub i h),nd⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|g
      · exact hi
      · exact (mem_erase.mp (sub a g)).2

theorem shuffle_const (size : k ≤ S.card) (c : ℝ) : shuffle k S (fun _ => c) = c := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [shuffle]
    refine (expect_congr rfl ?_).trans (expect_const (card_pos.mp (by omega)) c)
    exact fun i hi => ih (by rw [card_erase_of_mem hi]; omega)

theorem shuffle_add (k : ℕ) (S : Finset I) (f g : List I → ℝ) :
    shuffle k S (fun L => f L+g L) = shuffle k S f + shuffle k S g := by
  induction k generalizing S f g with
  | zero => rfl
  | succ k ih =>
    rw [shuffle,shuffle,shuffle,← expect_add_distrib]
    exact expect_congr rfl (fun i _ => ih _ (fun L => f (i::L)) (fun L => g (i::L)))

theorem shuffle_expect (k : ℕ) (S : Finset I) (T : Finset A) (f : A → List I → ℝ) :
    shuffle k S (fun L => 𝔼 i ∈ T, f i L) = 𝔼 i ∈ T, shuffle k S (f i) := by
  induction k generalizing S f with
  | zero => rfl
  | succ k ih =>
    simp only [shuffle]
    rw [expect_comm T S]
    exact expect_congr rfl fun i _ => ih _ (fun a L => f a (i::L))

variable [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] {M : Matching I G}
    {x : I → G} {c : ℝ}

theorem plan_shuffle (q : ShortPlan x M c) (ok : M.Valid x)
    (card : Fintype.card I = Fintype.card G) :
    c = shuffle (M.pending.card-1) M.pending (fun L => eval true x L M) := by
  induction q with
  | @leaf M one => rw [one,Nat.sub_self]; rfl
  | @node M two c children ih =>
    have len : 1 < M.pending.card := by rwa [ok.pending_holes card]
    let k := M.pending.card-2
    rw [show M.pending.card-1=k+1 by unfold k; omega,shuffle,choices,
      ← expect_eq_sum_div_card,expect_product]
    refine expect_congr rfl fun i hi => ?_
    simp only [eval]
    rw [shuffle_expect k (M.pending.erase i) M.holes.offDiag
      (fun p L => (charge true M x i p:ℝ)+eval true x L (after true M x i p))]
    refine expect_congr rfl fun p hp => ?_
    have child := ih (i,p) (mem_product.mpr ⟨hi,hp⟩)
      ((takeShort_exec ok (mem_pending.mp hi) hp).valid ok)
    have size : k ≤ (M.pending.erase i).card := by
      rw [card_erase_of_mem hi]
      unfold k
      omega
    rw [show (takeShort M x i p).pending = M.pending.erase i from pending_extend,
      card_erase_of_mem hi, Nat.sub_sub] at child
    rw [shuffle_add k _ (fun _ => (charge true M x i p:ℝ))
      (fun L => eval true x L (after true M x i p)),shuffle_const size,child,← toll_choosePair]
    rfl

end ModularGame.Lower.Binary
