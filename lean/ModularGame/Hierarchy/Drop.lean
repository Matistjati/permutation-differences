import ModularGame.Hierarchy.Redirect

/-!
# Excess, active values and the gain of one operation

Inserting deficit occurrences cannot increase any individual
excess. Removing z active occurrences decreases the sum of
excesses by at least the smaller of z and r.
-/
open Finset
noncomputable section
namespace ModularGame.Hierarchy

theorem min_sum {J : Type*} (P : Finset J) (f : J → ℕ) (r : ℕ) :
    min (∑ j ∈ P, f j) r ≤ ∑ j ∈ P, min (f j) r := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert j P hj ih =>
    rw [sum_insert hj,sum_insert hj]
    omega

variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M N : State G} {g : G → ℕ} {p x : ℕ → G} {F B : Block} {R : Finset G}
  {w r D : ℕ}

def State.gap (M : State G) (g : G → ℕ) (d : G) := M.count d - g d

def State.error (M : State G) (g : G → ℕ) := ∑ d, M.gap g d

def State.active (M : State G) (g : G → ℕ) (r : ℕ) :=
  M.S.filter (fun v => r ≤ M.gap g (M.label v))

theorem State.error_bound (M : State G) (g : G → ℕ) :
    M.error g ≤ Fintype.card G := by
  have mass : (∑ d, M.count d) = M.S.card := by
    rw [show (∑ d, M.count d) = _ from sum_card_fiberwise_eq_card_filter M.S univ M.label]
    simp
  exact (sum_le_sum (s:=univ) (fun d _ => Nat.sub_le (M.count d) (g d))).trans
    (mass.le.trans (card_le_univ _))

theorem State.zero (no : M.error g = 0) : ∀ d, M.count d ≤ g d := by
  intro d
  have le : M.gap g d ≤ M.error g :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  unfold State.gap at le
  omega

theorem active_sum (g : G → ℕ) (r : ℕ) (sub : R ⊆ M.S) :
    (R ∩ M.active g r).card =
      ∑ d, if r ≤ M.gap g d then freq R M.label d else 0 := by
  rw [← sum_filter]
  change _ = ∑ d ∈ univ.filter (fun d => r ≤ M.gap g d), (R.filter (fun i => M.label i=d)).card
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_inter,State.active,mem_univ,true_and]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩

def Deficit (M : State G) (g : G → ℕ) (x : ℕ → G) (D : ℕ) :=
  ∀ d, freq (range D) x d ≤ g d - M.count d

def Fall (M N : State G) (g : G → ℕ) (R : Finset G) :=
  ∀ d, N.count d + freq R M.label d ≤ M.count d + (g d - M.count d)

omit [Fintype G] in
theorem Fall.decrease (q : Fall M N g R) (d : G) :
    N.gap g d + min (freq R M.label d) (M.gap g d) ≤ M.gap g d := by
  unfold State.gap
  have := q d
  omega

theorem Fall.drop (q : Fall M N g R) (sub : R ⊆ M.S) (r : ℕ) :
    N.error g + min (R ∩ M.active g r).card r ≤ M.error g := by
  let f (d : G) := if r ≤ M.gap g d then freq R M.label d else 0
  rw [active_sum g r sub]
  apply (Nat.add_le_add_left (min_sum univ f r) _).trans
  unfold State.error
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d _
  apply le_trans _ (q.decrease d)
  unfold f
  split <;> omega

structure Improves (M N : State G) (g : G → ℕ) (r w : ℕ) : Prop where
  mono : ∀ d, N.gap g d ≤ M.gap g d
  progress : N.error g + min w r ≤ M.error g
  holes : N.S.card ≤ M.S.card
  charge : N.S.card < M.S.card → M.S.card ≤ N.S.card+1 ∧ N.error g+r ≤ M.error g

theorem Fall.improves (q : Fall M N g R) (sub : R ⊆ M.S)
    (marked : w ≤ (R ∩ M.active g r).card) (size : N.S.card ≤ M.S.card)
    (pay : N.S.card < M.S.card → M.S.card ≤ N.S.card+1 ∧ r ≤ w) :
    Improves M N g r w := by
  have h := q.drop sub r
  refine ⟨fun d => by have := q.decrease d; omega,by omega,size,?_⟩
  intro hp
  obtain ⟨a,b⟩ := pay hp
  exact ⟨a,by omega⟩

theorem idle (M : State G) (g : G → ℕ) (r : ℕ) :
    Improves M M g r 0 := ⟨fun _ => le_rfl,by simp,le_rfl,by simp⟩

theorem single_drop (pos : 0 < M.error g) :
    ∃ v ∈ M.active g 1, Improves M ⟨M.S.erase v,M.σ⟩ g 1 1 := by
  obtain ⟨d,hd⟩ : ∃ d, 0 < M.gap g d := by
    by_contra! h
    exact pos.not_ge (by simpa [State.error] using sum_le_sum (s:=univ) (fun d _ => h d))
  have p : 0 < M.count d := (hd.trans_le (Nat.sub_le _ _))
  obtain ⟨v,hv,eq⟩ := mem_image.mp (freq_pos.mp p)
  have active : v ∈ M.active g 1 := mem_filter.mpr ⟨hv,by rw [eq]; exact hd⟩
  let N := State.mk (M.S.erase v) M.σ
  have sub : ({v} : Finset G) ⊆ M.S := singleton_subset_iff.mpr hv
  have q : Fall M N g {v} := by
    intro a
    apply le_trans _ (Nat.le_add_right _ _)
    have h := degree_diff sub M.label a
    rw [sdiff_singleton_eq_erase] at h
    exact h.le
  refine ⟨v,active,q.improves sub ?_ card_erase_le ?_⟩
  · simp [active]
  intro _
  have := card_erase_add_one hv
  exact ⟨this.ge,le_rfl⟩

structure Operation (M N : State G) (p : ℕ → G) (F : Block) : Prop where
  changed : Redirect M N p (keep M p F) (remove M p (keep M p F))

theorem legal_update (deficit : Deficit M g x D) (s : G)
    (legal : Legal (trajectory M.σ x D s) D r
      (visit (M.active g r) (trajectory M.σ x D s)) F) :
    let p := trajectory M.σ x D s
    ∃ N, Operation M N p F ∧ Improves M N g r (weight (visit (M.active g r) p) F) := by
  intro p
  let B := keep M p F
  let R := remove M p B
  have sub : B ⊆ range D := (keep_sub _ _ _).trans legal.1
  obtain ⟨left,right⟩ : Set.InjOn p ↑F ∧ Set.InjOn (head p) ↑F := by
    rcases legal.2 with c|⟨_,_,_,q⟩
    · exact ⟨c.left,c.right⟩
    exact ⟨q.left,q.right⟩
  obtain ⟨N,q⟩ := redirect M left right
  have fall : Fall M N g R := by
    intro d
    rw [q.count (x:=x) (fun i hi => traversal M.σ x s (mem_range.mp (sub hi))) d]
    exact Nat.add_le_add_left
      ((card_le_card (filter_subset_filter _ sub)).trans (deficit d)) _
  have size : N.S.card + R.card = M.S.card + B.card := q.size
  have heads_le : B.card ≤ R.card := by
    rw [← card_image_of_injOn q.right]
    exact card_le_card subset_union_left
  refine ⟨N,⟨q⟩,fall.improves q.inside (target_count (filter_subset _ _) right) (by omega) ?_⟩
  intro lt
  rcases legal.2 with c|⟨enough,a,b,path⟩
  · have eq : R.card = B.card := by
      rw [show R = B.image (head p) from remove_closed M c,card_image_of_injOn q.right]
    omega
  have le : R.card ≤ B.card + 1 := by
    apply (card_le_card (remove_path M path)).trans
    rw [← card_image_of_injOn q.right]
    exact card_insert_le _ _
  exact ⟨by omega,enough⟩

end ModularGame.Hierarchy
