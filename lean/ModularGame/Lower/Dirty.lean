import ModularGame.Lower.Clean

/-!
# Updating after an exceptional step

Even when the two runs need not agree, the clean record count decreases
by at most fifteen. This is pathwise and does not use independence.
-/
open Finset ModularGame.Matching Function
noncomputable section
namespace ModularGame.Lower.Binary
open Action
variable {A I : Type*} [DecidableEq A] [DecidableEq I] {n : ℕ} [NeZero n]
    {R : A → Gap} {J : A → ZMod n} {K S : Finset A} {σ : Equiv.Perm A}
    {M : Matching I (ZMod n)} {x : I → ZMod n} {y : I → Bool} {i e : I}
    {s t h z p : ZMod n} {g : Gap} {L : List I}

omit [NeZero n] in
theorem unchanged (i : A) (d : Action A) (j : A) (iw : i ≠ d.win) (ij : i ≠ j) :
    updated R d j i = R i := by
  rw [updated,ite_eq_right ij,middle_ne _ _ iw]
  exact Gap.view_view _ _

omit [DecidableEq A] in
theorem exceptional_keep (ok : M.Valid x) (fresh : i ∉ M.used)
    (tr : M.Trace x h s L z) (eq : h=x i+s+t) (fs : M.Free s)
    (tile : Tile M x (bit n false) (dir n false) p g)
    (unhit : ∀ j ∈ M.path x h s, p ∉ near M (M.src j)) (ps : p ≠ s) (pt : p ≠ t)
    (lo : g.left (bit n false) (dir n false) p ≠ h-z)
    (hi : g.right (bit n false) (dir n false) p ≠ h-z) :
    Tile (M.extend x h s t i) x (bit n false) (dir n false) p g := by
  have preserve (q a : ZMod n) (old : Has M x q a) (hit : p ∈ near M q) :
      Has (M.extend x h s t i) x q a := by
    refine old.preserve fresh ?_ t
    intro reach
    obtain ⟨j,hj,rfl,_⟩ := old
    exact unhit j (mem_path.mpr ⟨hj,reach⟩) hit
  refine ⟨extend_free ok fs tile.hole ps pt,?_,?_,tile.left.preserve tr ok eq lo.symm,
    tile.right.preserve tr ok eq hi.symm⟩
  · intro j pos le
    exact preserve _ _ (tile.before j pos le) (near_iff.mpr (.inr (tile.before.zone tile.hole le)))
  · intro j pos le
    exact preserve _ _ (tile.rest j pos le) (near_iff.mpr (.inl (tile.rest.zone tile.hole le)))

omit [DecidableEq A] [DecidableEq I] [NeZero n] in
theorem at_most_one {f : A → ZMod n} (inj : Set.InjOn f ↑K) (z : ZMod n) :
    (K.filter fun i => f i=z).card ≤ 1 :=
  card_le_one.mpr (fun _ hi _ hj => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

theorem dirty_update (q : Align R J K σ M x false)
    (ok : M.Valid x) (model : Model x y e) (fresh : i ∉ M.used) (fs : M.Free s)
    (eq : h=x i+s+t) (d : Action A) :
    ∃ K' ⊆ K.erase d.lose, K.card ≤ K'.card+15 ∧
      Align (updated R d (neighbor d.front d.lose σ)) J K'
        (cut d.front d.lose σ) (M.extend x h s t i) x false := by
  let j := neighbor d.front d.lose σ
  obtain ⟨L,z,tr⟩ := trace_exists ok fs h
  obtain ⟨B,hB,bnd⟩ := damage model ok fs h
  let F := insert s (insert t B)
  let touch := K.filter fun i => J i ∈ F
  let lo := K.filter fun i => low R J false i=h-z
  let hi := K.filter fun i => high R J false i=h-z
  let D := insert d.lose (insert d.win (insert j (touch ∪ lo ∪ hi)))
  have count : D.card ≤ 15 := by
    have l : lo.card ≤ 1 := at_most_one q.low_inj _
    have r : hi.card ≤ 1 := at_most_one q.high_inj _
    have cap : touch.card ≤ 10 := by
      have inj := q.inj.mono (show (↑touch : Set A) ⊆ ↑K from fun _ hx => (mem_filter.mp hx).1)
      rw [← card_image_of_injOn inj]
      have sub : touch.image J ⊆ F := by
        intro a ha
        obtain ⟨i,h,rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp h).2
      refine (card_le_card sub).trans ?_
      exact (card_insert_le _ _).trans (by have := card_insert_le t B; omega)
    apply (card_insert_le _ _).trans
    have a := card_insert_le d.win (insert j (touch ∪ lo ∪ hi))
    have b := card_insert_le j (touch ∪ lo ∪ hi)
    have c := card_union_le (touch ∪ lo) hi
    have d := card_union_le touch lo
    omega

  have split (a : A) (ha : a ∈ K \ D) :
      a ∈ K ∧ a ≠ d.lose ∧ a ≠ d.win ∧ a ≠ j ∧ J a ≠ s ∧ J a ≠ t ∧
      J a ∉ B ∧ low R J false a ≠ h-z ∧ high R J false a ≠ h-z := by
    obtain ⟨inK,no⟩ := mem_sdiff.mp ha
    simp only [D,touch,lo,hi,F,mem_insert,mem_union,mem_filter,inK,true_and,not_or] at no
    tauto
  have stay (a : A) (ha : a ∈ K \ D) : updated R d j a = R a :=
    unchanged _ _ _ (split a ha).2.2.1 (split a ha).2.2.2.1
  refine ⟨K \ D,fun a ha => mem_erase.mpr ⟨(split a ha).2.1,(split a ha).1⟩,?_,?_,?_,?_⟩
  · have le : K ⊆ K \ D ∪ D := by
      intro a ha
      by_cases h : a ∈ D
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have := (card_le_card le).trans (card_union_le _ _)
    omega
  · exact q.inj.mono (fun _ ha => (mem_sdiff.mp ha).1)
  · intro a ha
    obtain ⟨ai,_,_,_,ps,pt,dis,l,r⟩ := split a ha
    rw [stay a ha]
    exact exceptional_keep ok fresh tr eq fs (q.tile a ai)
      (fun i hg e => dis (bnd i hg e)) ps pt l r
  · intro a ha b hb
    have ax := split a ha
    have bx := split b hb
    have edge : face d.front (cut d.front d.lose σ) a = face d.front σ a := by
      rw [cut_edge ax.2.1,ite_eq_right ax.2.2.2.1]
    have back : face d.front (cut d.front d.lose σ) b = face d.front σ b := by
      rw [cut_edge bx.2.1,ite_eq_right bx.2.2.2.1]
    have eq_succ : cut d.front d.lose σ a=b ↔ σ a=b := by
      cases vf : d.front
      · rw [vf] at edge
        exact iff_of_eq (congrArg (fun z => z=b) edge)
      · rw [vf] at back
        change (cut true d.lose σ).symm b = σ.symm b at back
        rw [← Equiv.eq_symm_apply,← Equiv.eq_symm_apply,back]
    unfold high low
    rw [stay a ha,stay b hb]
    have q' := q.adj a ax.1 b bx.1
    change _ ↔ cut d.front d.lose σ a=b
    rw [eq_succ]
    exact q'

end ModularGame.Lower.Binary
