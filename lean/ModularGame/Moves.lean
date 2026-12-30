import ModularGame.Balls
import ModularGame.Differences

/-!
# A logarithmic set of allowed moves

Average overlaps with translates to grow a seed ball. Join its moves
to a small family spanning the entire subgroup. The resulting balls
support kernels at every scale between the original set size and the
order of the subgroup.
-/
open Finset
noncomputable section
namespace ModularGame.Flow
open Mixing
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {D S T : Finset G} {a b : G} {j k : ℕ}

theorem overlap_total (S : Finset G) :
    ∑ v, overlap S v = S.card * S.card := by
  have eq : ∑ v, (overlap S v:ℝ) = S.card * (S.card:ℝ) := by
    rw [← weight_mask]
    simp [weight,mask]
  exact_mod_cast eq

theorem small_overlap (ha : a ∈ D) (Z : Finset G) :
    ∃ b ∈ D, D.card * (Z ∩ shift Z (b-a)).card ≤ Z.card * Z.card := by
  let f (b : G) := overlap Z (b-a)
  obtain ⟨b,hb,min⟩ := exists_min_image D f ⟨a,ha⟩
  refine ⟨b,hb,?_⟩
  change D.card * f b ≤ _
  calc
    _ = ∑ _ ∈ D, f b := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ t ∈ D, f t := sum_le_sum min
    _ = ∑ v ∈ D.image (fun t => t-a), overlap Z v := by
      exact (sum_image (f:=overlap Z) (show Set.InjOn (fun t => t-a) ↑D from
        fun _ _ _ _ e => sub_left_inj.mp e)).symm
    _ ≤ ∑ v, overlap Z v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := overlap_total Z

theorem seed_grow (sub : S ⊆ D) (ha : a ∈ S)
    (small : 2*(ball S k).card < D.card) :
    ∃ T ⊆ D, a ∈ T ∧ T.card ≤ S.card+1 ∧
      3 * (ball S k).card ≤ 2 * (ball T (k+1)).card := by
  let Z := ball S k
  obtain ⟨b,hb,over⟩ := small_overlap (sub ha) Z
  let T := insert b S
  let Y := shift Z (b-a)
  have old := ball_mono (subset_insert b S) k
  have step : Z ⊆ ball T (k+1) :=
    old.trans (ball_pad ⟨b,mem_insert_self _ _⟩ (Nat.le_succ _))
  have more : Y ⊆ ball T (k+1) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_ball.mpr (.step (mem_ball.mp (old hv)) (mem_insert_self _ _)
      (mem_insert_of_mem ha))
  have add := card_union_add_card_inter Z Y
  have size := card_le_card (union_subset step more)
  have same : Y.card = Z.card := shift_card Z _
  have half : 2*(Z ∩ Y).card ≤ Z.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D.card by omega)
    have h := Nat.mul_le_mul_right Z.card small.le
    change 2*Z.card*Z.card ≤ D.card*Z.card at h
    change D.card * (Z ∩ Y).card ≤ Z.card * Z.card at over
    linarith
  refine ⟨T,insert_subset hb sub,mem_insert_of_mem ha,card_insert_le _ _,?_⟩
  change 3*Z.card ≤ _
  omega

theorem seed_size (ha : a ∈ D) (k : ℕ) :
    ∃ S ⊆ D, a ∈ S ∧ S.card ≤ k+1 ∧
      (D.card ≤ 2*(ball S k).card ∨ 3^k ≤ 2^k * (ball S k).card) := by
  induction k with
  | zero =>
    refine ⟨{a},singleton_subset_iff.mpr ha,mem_singleton_self _,by simp,Or.inr ?_⟩
    rw [pow_zero,pow_zero,one_mul]
    exact card_pos.mpr ⟨0,mem_ball.mpr .zero⟩
  | succ k ih =>
    obtain ⟨S,sub,mem,sz,large⟩ := ih
    by_cases sat : D.card ≤ 2*(ball S k).card
    · exact ⟨S,sub,mem,by omega,Or.inl (sat.trans (Nat.mul_le_mul_left 2
        (card_le_card (ball_pad ⟨a,mem⟩ (Nat.le_succ k)))))⟩
    · obtain ⟨T,ht,at',st,gt⟩ := seed_grow sub mem (Nat.lt_of_not_ge sat)
      refine ⟨T,ht,at',by omega,Or.inr ?_⟩
      rw [pow_succ,pow_succ]
      have h := Nat.mul_le_mul_right 3 (large.resolve_left sat)
      have e := Nat.mul_le_mul_left (2^k) gt
      linarith

theorem small_seed (ha : a ∈ D) (big : Fintype.card G < 2^j) :
    ∃ S ⊆ D, a ∈ S ∧ S.card ≤ 2*j+1 ∧
      D.card ≤ 2*(ball S (2*j)).card := by
  obtain ⟨S,sub,mem,sz,large⟩ := seed_size ha (2*j)
  refine ⟨S,sub,mem,sz,large.resolve_right ?_⟩
  have e : 2^(2*j) * 2^j ≤ 3^(2*j) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) j
  have hi := (card_le_univ (ball S (2*j))).trans_lt big
  exact Nat.not_le.mpr ((Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 2^(2*j))).trans_le e)

theorem radius_bound {d r s : ℕ} (dp : 0 < d) (lo : d ≤ s)
    (hi : s ≤ (reach S).card) (ne : S.Nonempty)
    (seed : d ≤ 2*(ball S r).card) :
    ∃ k, s ≤ (ball S k).card ∧ k*d ≤ 3*(2*r+1)*s := by
  let t := (2*s)/d + 1
  have up : t*d ≤ 3*s := by
    have e := Nat.div_mul_le_self (2*s) d
    unfold t
    rw [add_mul,one_mul]
    omega
  have low : 2*s ≤ t*d := by
    have e : 2*s < (2*s)/d*d + d := Nat.lt_div_mul_add dp
    unfold t
    rw [add_mul,one_mul]
    omega
  have pack : s ≤ t*(ball S r).card := by
    have enough := low.trans (Nat.mul_le_mul_left t seed)
    linarith
  refine ⟨t*(2*r+1),(le_min hi pack).trans (ball_growth ne t r),?_⟩
  have h := Nat.mul_le_mul_left (2*r+1) up
  linarith

/-- At most 4j+1 allowed moves suffice whenever 2^j exceeds the
group order. The same subset works at all intermediate scales. -/
theorem small_moves (ha : a ∈ D) (big : Fintype.card G < 2^j) :
    ∃ T ⊆ D, a ∈ T ∧ T.card ≤ 4*j+1 ∧ reach T = reach D ∧
      ∀ s, D.card ≤ s → s ≤ (reach D).card →
        ∃ k, s ≤ (ball T k).card ∧ k*D.card ≤ 3*(4*j+1)*s := by
  obtain ⟨S,sub,mem,sz,seed⟩ := small_seed ha big
  obtain ⟨U,hu,su,span⟩ := small_span D big
  have cover : reach (S ∪ U) = reach D := by
    apply Subset.antisymm (reach_mono (union_subset sub hu))
    rw [← span]
    exact reach_mono subset_union_right
  have cnt := card_union_le S U
  have pos := card_pos.mpr ⟨a,ha⟩
  refine ⟨S ∪ U,union_subset sub hu,mem_union_left _ mem,by omega,cover,?_⟩
  intro s lo hi
  rw [← cover] at hi
  have start : D.card ≤ 2*(ball (S ∪ U) (2*j)).card :=
    seed.trans (Nat.mul_le_mul_left _ (card_le_card (ball_mono subset_union_left _)))
  have e := radius_bound pos lo hi ⟨a,mem_union_left _ mem⟩ start
  rwa [show 4*j = 2*(2*j) by ring]

end ModularGame.Flow
