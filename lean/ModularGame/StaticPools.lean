import ModularGame.ManyPrefix

/-!
# Static pools and the complete many-value initialization

Reserve one occurrence of each selected label. The pools each have
4b entries. Use 7b temporary indices with the heavy values so the
prefix leaves exactly b holes. The dynamic case needs no padding.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Retire

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {X Y : Finset G}
  {w L u b V : ℕ}

omit [AddCommGroup G] [Fintype G] in
theorem representatives [Nonempty I] (sub : X ⊆ univ.image x) :
    ∃ A : Finset I, A.image x = X ∧ Set.InjOn x ↑A ∧ A.card = X.card := by
  obtain ⟨i,_,inj,labels⟩ :=
    choose_indices (g:=id) (W:=X) (fun _ h => sub h) (Set.injOn_id _)
  have size := card_image_iff.mpr inj
  have eq : (X.image i).image x = X := by
    rw [image_image]
    exact (image_congr labels).trans image_id
  exact ⟨_,eq,card_image_iff.mp (by rw [eq,size]),size⟩

omit [AddCommGroup G] [Fintype G] [Fintype I] in
theorem lifted (x : I → G) (p : Fin V → G) (A : Finset I) :
    (original V A).image (augmented x p) = A.image x := by
  rw [original,image_image]
  rfl

theorem fixed (s : Setup (Fintype.card G) L u b) (size : Fintype.card I = Fintype.card G)
    (many : u ≤ (univ.image x).card) (big : Fintype.card G < 2^w)
    (mass : 5*(Refresh.light x u).card ≤ Fintype.card G) :
    ∃ (R : Finset I) (D : Finset G) (p : Fin (7*b) → G), Start x R D p L b w := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact s.scale.np)
  let S := univ.image x
  have sp := s.scale.mp.trans_le many
  have enough : 2*(4*b) ≤ S.card := by
    have := s.small
    unfold S
    omega
  obtain ⟨Y,ys,cy,good⟩ := Spread.sample S enough (le_refl _) sp
  have supply := card_sdiff_add_card_eq_card ys
  obtain ⟨X,xs,cx⟩ := exists_subset_card_eq (by omega : 4*b ≤ (S \ Y).card)
  obtain ⟨A,ax,ai,ac⟩ := representatives (x:=x) (xs.trans sdiff_subset)
  obtain ⟨B,byLabel,bi,bc⟩ := representatives (x:=x) ys
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i ha hb
    have l : x i ∈ X := ax ▸ mem_image_of_mem x ha
    have r : x i ∈ Y := byLabel ▸ mem_image_of_mem x hb
    exact (mem_sdiff.mp (xs l)).2 r
  have count : (A ∪ B).card = 7*b+b := by rw [card_union_of_disjoint dis,ac,bc,cx,cy]; omega
  obtain ⟨D,p,pad⟩ := heavy s size mass (7*b)
  refine ⟨A ∪ B,D,p,count,le_rfl,pad,?_⟩
  intro M pref
  obtain ⟨holes,clear⟩ := pref.start size count
  have apart : Disjoint (original (7*b) A) (original (7*b) B) := by
    apply disjoint_left.mpr
    intro i ha hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact disjoint_left.mp dis hj ((original_mem _ _ _).mp hb)
  have pools : Pools M (augmented x p) (original (7*b) A) (original (7*b) B) := by
    refine ⟨apart,clear.mono_right (image_mono _ subset_union_left),
      clear.mono_right (image_mono _ subset_union_right),?_,?_⟩
    · exact card_image_iff.mp (by rw [lifted,original_count,card_image_iff.mpr ai])
    · exact card_image_iff.mp (by rw [lifted,original_count,card_image_iff.mpr bi])
  refine Or.inr ⟨_,_,4*b,S.card,pools,?_,?_,?_,?_⟩
  · rw [holes,original_count,ac,cx]
    omega
  · rw [holes,original_count,bc,cy]
    omega
  · exact s.scale.lower.trans (Nat.mul_le_mul_right _ many)
  · rw [lifted,byLabel]
    exact good.spread cy sp big

theorem start (s : Setup (Fintype.card G) L u b) (size : Fintype.card I = Fintype.card G)
    (many : u ≤ (univ.image x).card) (big : Fintype.card G < 2^w) :
    ∃ (R : Finset I) (D : Finset G) (V : ℕ) (p : Fin V → G), Start x R D p L b w := by
  rcases le_total (Fintype.card G) (5*(Refresh.light x u).card) with rich | rich
  · obtain ⟨R,D,p,init⟩ := dynamic s size rich w
    exact ⟨R,D,0,p,init⟩
  obtain ⟨R,D,p,init⟩ := fixed s size many big rich
  exact ⟨R,D,7*b,p,init⟩

end ModularGame.Many
