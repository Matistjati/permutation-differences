import ModularGame.ManySetup

/-!
# Realizing the prefix before two-exchange batches

At most eight times the initial hole count is removed from the
original list. At least half the required support remains. The
same construction works with no extra indices and with temporary
copies drawn from the heavy labels.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Retire

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {A : Finset I}
  {w L u b V : ℕ} {p : Fin V → G} {D : Finset G}

omit [AddCommGroup G] [Fintype G] in
theorem support_left (x : I → G) (A : Finset I) (p : Fin V → G) :
    (univ.image x).card ≤ ((original V A)ᶜ.image (augmented x p)).card + A.card := by
  have sub : univ.image x ⊆ (original V A)ᶜ.image (augmented x p) ∪ A.image x := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    by_cases h : i ∈ A
    · exact mem_union_right _ (mem_image_of_mem x h)
    · exact mem_union_left _ (mem_image.mpr ⟨Sum.inl i,by simp [h],rfl⟩)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

structure Start (x : I → G) (A : Finset I) (D : Finset G) (p : Fin V → G)
    (L b w : ℕ) : Prop where
  count : A.card = V+b
  copies : V ≤ 7*b
  padded : Padded x univ D p (Fintype.card G) (L^2)
  next : ∀ M, Prefix x p A M → Fuel M (augmented x p) L w

theorem Start.realize (a : Start x A D p L b w) (s : Setup (Fintype.card G) L u b)
    (size : Fintype.card I = Fintype.card G) (many : u ≤ (univ.image x).card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) :
    ∃ M c, Prefix x p A M ∧ M.holes.card = b ∧ Fuel M (augmented x p) L w ∧
      Block.Realized (augmented x p) (original V A)ᶜ L 2 w M c ∧
      c ≤ Block.totalCost (Fintype.card G) L 2 w := by
  have left : u ≤ 2*((original V A)ᶜ.image (augmented x p)).card := by
    have le := support_left x A p
    have small := s.small
    have copies := a.copies
    have count := a.count
    omega
  have eq : (original V A)ᶜ.card + b = Fintype.card G := by
    rw [prefix_size size a.count,Nat.sub_add_cancel s.order]
  obtain ⟨M,c,run,ok,used,work⟩ := Block.realize eq (s.base left) big wl
  have pref : Prefix x p A M := ⟨ok,used⟩
  exact ⟨M,c,pref,(pref.start size a.count).1,a.next _ pref,run,work⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq I] in
theorem empty_amount (x : I → G) (p : Fin 0 → G) (d : G) :
    freq univ (augmented x p) d = freq univ x d := by
  change Few.amount (augmented x p) univ d = Few.amount x univ d
  rw [total_amount]
  simp [Few.amount]

theorem dynamic (s : Setup (Fintype.card G) L u b) (size : Fintype.card I = Fintype.card G)
    (mass : Fintype.card G ≤ 5*(Refresh.light x u).card) (w : ℕ) :
    ∃ (A : Finset I) (D : Finset G) (p : Fin 0 → G), Start x A D p L b w := by
  let p : Fin 0 → G := Fin.elim0
  obtain ⟨A,_,card⟩ := exists_subset_card_eq
    (by rw [card_univ,size]; exact s.order : b ≤ (univ : Finset I).card)
  have count : A.card = 0+b := by rw [zero_add,card]
  refine ⟨A,∅,p,count,Nat.zero_le _,⟨fun i => Fin.elim0 i,?_⟩,?_⟩
  · intro d
    simp [Few.amount]
  · intro M pref
    have eq := (pref.start size count).1
    have many : (Refresh.light x u).card ≤ (Refresh.light (augmented x p) u).card := by
      rw [← original_count 0]
      apply card_le_card
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,by rw [empty_amount]; exact (mem_filter.mp hi).2⟩
    exact Or.inl ⟨by rw [Fintype.card_sum,Fintype.card_fin,size,add_zero],u,
      mass.trans (Nat.mul_le_mul_left _ many),by rw [eq]; exact s.room,s.cap,s.scale.lp⟩

omit [AddCommGroup G] in
theorem heavy (s : Setup (Fintype.card G) L u b) (size : Fintype.card I = Fintype.card G)
    (mass : 5*(Refresh.light x u).card ≤ Fintype.card G) (V : ℕ) :
    ∃ (D : Finset G) (p : Fin V → G), Padded x univ D p (Fintype.card G) (L^2) := by
  let D := univ.filter (fun d => u < freq univ x d)
  have complement : (Refresh.light x u)ᶜ ⊆ univ.filter (fun i => x i ∈ D) := by
    intro i hi
    have high : u < freq univ x (x i) :=
      lt_of_not_ge (fun e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,high⟩⟩
  have dense : Fintype.card G ≤ 3 * ∑ d ∈ D, Few.amount x univ d := by
    unfold Few.amount
    rw [sum_card_fiberwise_eq_card_filter]
    have bound := card_le_card complement
    rw [card_compl,size] at bound
    omega
  have enough (d : G) (hd : d ∈ D) : Fintype.card G ≤ 2*L^2*Few.amount x univ d := by
    have h : u ≤ Few.amount x univ d := (mem_filter.mp hd).2.le
    linarith only [s.scale.lower,Nat.mul_le_mul_right (L^2) h,s.scale.np]
  exact ⟨D,Retire.distribute s.scale.np dense enough V⟩

end ModularGame.Many
