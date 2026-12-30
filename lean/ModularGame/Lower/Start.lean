import ModularGame.Lower.Induction

/-!
# Starting with n singleton gaps

The initial naming is uniform over all cycles. Every naming represents
the same empty real matching. The resulting explicit two-sided bound
applies to any fixed balanced order with up to one exceptional occurrence.
-/
open Finset ModularGame.Matching Function
open scoped BigOperators
noncomputable section
namespace ModularGame.Lower.Binary
open Action Scene

variable {I : Type*} [DecidableEq I] {n : ℕ} [NeZero n] {σ : Equiv.Perm (ZMod n)}
    {x : I → ZMod n} {y : I → Bool} {e : I} {L : List I}

def singletons (n : ℕ) : ZMod n → Gap := fun _ => ⟨0,0⟩

theorem naming (q : Circle univ σ) :
    ∃ J : Equiv.Perm (ZMod n), ∀ i, J (σ i) = J i+1 := by
  let f (z : ZMod n) := (σ ^ z.val) 0
  have eq (j k : ℕ) : (σ^j) 0 = (σ^k) 0 ↔ (j:ZMod n)=k := by
    rw [q.oneCycle.pow_apply_eq_pow_apply (mem_univ _),card_univ,ZMod.card,
      ZMod.natCast_eq_natCast_iff]
  have inj : Injective f := by
    intro i j h
    simpa using (eq _ _).mp h
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  have succ (z : ZMod n) : σ (E z) = E (z+1) := by
    change σ ((σ^z.val) 0) = (σ^(z+1).val) 0
    rw [← Equiv.Perm.mul_apply,← pow_succ',eq]
    simp
  refine ⟨E.symm,fun i => ?_⟩
  apply E.injective
  rw [E.apply_symm_apply,← succ,E.apply_symm_apply]

omit [DecidableEq I] in
theorem initial_ready (q : Circle univ σ) (x : I → ZMod n) (len : L.length+1=n)
    (nd : L.Nodup) :
    ∃ C : Scene (ZMod n) I n, C.Ready x L univ (singletons n) σ ∧
      C.M=empty _ _ ∧ C.K=univ := by
  obtain ⟨J,g⟩ := naming q
  refine ⟨⟨empty _ _,J,univ⟩,⟨empty_valid _,Fixed.initial _ (by rw [ZMod.card,len]) nd,
    Subset.rfl,?_,?_⟩,rfl,rfl⟩
  · refine ⟨J.injective.injOn,?_,?_⟩
    · intro i _
      constructor <;> simp [singletons,Run,empty,Free,Open] <;> omega
    · intro i _ j _
      change high (singletons n) J false i = low (singletons n) J false j ↔ σ i=j
      simp only [high,low,singletons,Gap.view_false,Gap.left,Gap.right,bit,dir,
        Bool.false_eq_true,ite_false,add_zero,zero_smul,sub_zero,one_smul,zero_add]
      rw [← g,J.injective.eq_iff]
  · change Set.BijOn J ↑(univ : Finset (ZMod n)) ↑(empty I (ZMod n)).holes
    rw [empty_holes,coe_univ]
    exact ⟨fun _ _ => trivial,J.injective.injOn,fun p _ => ⟨_,trivial,J.apply_symm_apply p⟩⟩

omit [DecidableEq I] in
theorem initial_balance (len : L.length+1=n)
    (many : ∀ v, n ≤ 2*supply y v L+4) :
    Balanced n univ (singletons n) y L := by
  refine ⟨by rw [card_univ,ZMod.card,len],by simp [total,singletons,Gap.w,ZMod.card],?_⟩
  intro v
  exact (many v).trans (by omega)

theorem initial_value (n : ℕ) [NeZero n] :
    value n univ (singletons n) = -beta*n := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have z : 0 ≤ cap n n := by unfold cap; positivity
  simp [value,energy,singletons,Gap.value,square,Gap.w,ZMod.card,min_eq_right z]
  field_simp


theorem initial_fine (n : ℕ) [NeZero n] (e : I) (L : List I) :
    fine n n (univ : Finset (ZMod n)) e L ≤ 16384*(n:ℝ) := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have b : bank n n = 1024*(n:ℝ) := by unfold bank; field_simp
  have le : reserve e L ≤ 16 := by unfold reserve; split <;> norm_num
  rw [fine,b,debt,card_univ,ZMod.card,sub_self,zero_add]
  nlinarith

/-- Uniform in the prescribed order, with the tie broken in favor of
the first orientation. The additive linear term gives explicit constants
without a sufficiently-large-n qualifier. -/
theorem fixed_lower (model : Model x y e) (len : L.length+1=n) (nd : L.Nodup)
    (many : ∀ v, n ≤ 2*supply y v L+4) (cheap : Bool) (hn : 2 ≤ n) :
    rate*n*Real.log n ≤ 2*eval cheap x L (empty I (ZMod n)) + 16400*n := by
  let S := (univ : Finset (ZMod n))
  have setup (σ : Equiv.Perm (ZMod n)) : ∃ C : Scene (ZMod n) I n, σ ∈ orders S →
      C.Ready x L S (singletons n) σ ∧ C.M=empty _ _ ∧ C.K=univ := by
    by_cases h : σ ∈ orders S
    · obtain ⟨C,g⟩ := initial_ready (mem_orders.mp h) x len nd
      exact ⟨C,fun _ => g⟩
    · exact ⟨default,fun g => (h g).elim⟩
  choose C hC using setup
  have h := lower_bound cheap model (initial_balance len many) C (fun σ h => (hC σ h).1)
  have size : S.card=n := by rw [show S=univ from rfl,card_univ,ZMod.card]
  have point (σ : Equiv.Perm (ZMod n)) (hσ : σ ∈ orders S) :
      net cheap x e L S (singletons n) (C σ) ≤
      2*eval cheap x L (empty I (ZMod n)) + 16385*n := by
    obtain ⟨_,hm,hk⟩ := hC σ hσ
    rw [net,hm,hk,size,show S=univ from rfl,initial_value]
    have b : beta*(n:ℝ) ≤ n := mul_le_of_le_one_left (by positivity) (by norm_num [beta])
    linarith [initial_fine n e L]
  have cap := expect_le (orders_nonempty S) point
  rw [card_univ,ZMod.card] at h
  have pn : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos n)
  have log := mul_le_mul_of_nonneg_left (score_initial (by exact_mod_cast hn : 2 ≤ (n:ℝ)))
    (mul_pos rate_pos pn).le
  have tail : rate*n*33 ≤ n := by
    rw [mul_right_comm]
    exact mul_le_of_le_one_left pn.le (by norm_num [rate,beta])
  unfold S at cap
  linarith

theorem fixed_bounds (model : Model x y e) (len : L.length+1=n) (nd : L.Nodup)
    (many : ∀ v, n ≤ 2*supply y v L+4) (cheap : Bool) (hn : 2 ≤ n) :
    let work := eval cheap x L (empty I (ZMod n))
    rate*n*Real.log n ≤ 2*work+16400*n ∧ work ≤ 4*(n:ℝ)*Real.log n+n :=
  ⟨fixed_lower model len nd many cheap hn,fixed_upper model len nd cheap⟩

end ModularGame.Lower.Binary
