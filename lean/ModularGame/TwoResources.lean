import ModularGame.ProgressTail

/-!
# Packing a pair of resources

In the direct case both the starting hole and the new label must be
distinct across the chosen endpoints. The resources are all fibres
of the two corresponding functions on the representatives.
-/
open Finset
noncomputable section
namespace ModularGame.Direct
open ModularGame.Append Endpoints

variable {J G : Type*} [DecidableEq G] [Fintype G] [DecidableEq J]
  {E H : Finset G} {t g f : J → G} {a : G → J} {d r A K : ℕ}

def repeats (g : J → G) [Fintype J] :=
  (univ : Finset (J × J)).filter (fun p => g p.1 = g p.2)

def both (E : Finset G) (t g : J → G) (a : G → J) : G ⊕ G → Finset G :=
  Sum.elim (resource E t a) (resource E g a)

variable [Fintype J]

omit [Fintype G] [DecidableEq J] in
theorem mirror (g : J → G) : Mirror (repeats g) := by
  intro i j h
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩

theorem cover (E : Finset G) (t g : J → G) (a : G → J) :
    Covered E (blocks E a t (repeats g)) ∅ univ (both E t g a) := by
  intro p hp q hq edge
  apply Or.inr
  rcases mem_union.mp edge with x | y
  · have eq : g (a p) = g (a q) := (mem_filter.mp (mem_filter.mp x).2).2
    exact ⟨.inr (g (a q)),mem_univ _,mem_filter.mpr ⟨hp,eq⟩,mem_filter.mpr ⟨hq,rfl⟩⟩
  · exact ⟨.inl (t (a q)),mem_univ _,mem_filter.mpr ⟨hp,(mem_filter.mp y).2⟩,
      mem_filter.mpr ⟨hq,rfl⟩⟩

omit [DecidableEq J] [Fintype J] in
theorem total (E : Finset G) (t g : J → G) (a : G → J) :
    ∑ v, (both E t g a v).card = 2*E.card := by
  rw [Fintype.sum_sum_type]
  change ∑ v, (resource E t a v).card + ∑ v, (resource E g a v).card = _
  rw [resource_total E (fun _ => mem_univ _) a,resource_total E (fun _ => mem_univ _) a,two_mul]

omit [DecidableEq J] [Fintype G] in
theorem support_many (small : ∀ v, load f v ≤ K) :
    Fintype.card J ≤ (support f).card * K := by
  have mass : ∑ v ∈ support f, load f v = Fintype.card J := by
    simpa using (fiber_sum f (fun _ => 1)).symm
  rw [← mass]
  simpa only [smul_eq_mul] using sum_le_card_nsmul (support f) (load f) K (fun v _ => small v)

omit [Fintype G] [DecidableEq J] in
theorem distinct {W : Finset J} (clean : (↑W : Set J).Pairwise
    (fun i j => (i,j) ∉ repeats g)) : Set.InjOn g (↑W : Set J) := by
  intro i hi j hj eq
  by_contra ne
  exact clean hi hj ne (mem_filter.mpr ⟨mem_univ _,eq⟩)

def Enough (n m d A r : ℕ) := 6*(d*m^2+A*n) ≤ n*r*m

theorem budget {n m d A r u e : ℕ} (partner : m ≤ 3*u)
    (rate : Enough n m d A r) :
    allowance n m e A d 2 0 ≤ n*(r*(e*u)) := by
  have le : 6*(d*m^2 + A*n) ≤ n*r*(3*u) := rate.trans (Nat.mul_le_mul_left _ partner)
  have x := Nat.mul_le_mul_right e le
  unfold allowance
  linarith

variable [AddCommGroup G]

theorem selection [Nonempty J] (two : 2 ≤ H.card) (mem : ∀ i, t i ∈ H)
    (small : ∀ v, load f v ≤ K) (left : ∀ v, load t v ≤ d) (right : ∀ v, load g v ≤ d)
    (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ A)
    (rp : 0 < r) (rate : Enough (Fintype.card G) H.card d A r) :
    ∃ (h : G) (W : Finset J), Selected H f t (repeats g) h W ∧
      Set.InjOn g (↑W : Set J) ∧
      H.card * Fintype.card J ≤ 1536 * Fintype.card G * K * (1+4*r) * W.card := by
  obtain ⟨U,sub,partner,E,a,large,rep,avoid⟩ := restrict_support two f t
  have mass := (support_many small).trans (Nat.mul_le_mul_right _ large)
  have ep : 0 < E.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at mass
    exact Fintype.card_pos.not_ge mass
  have up : 0 < U.card := by omega
  have cap (v : G ⊕ G) (_ : v ∈ (univ : Finset (G ⊕ G))) :
      (both E t g a v).card ≤ d := by
    cases v with
    | inl v => exact resource_cap rep left v
    | inr v => exact resource_cap rep right v
  have none : ∑ h, (edges ∅ (eligible E U h)).card ≤ 0 := by simp [edges]
  obtain ⟨_,h,S,_,old,partners,_,clean,count⟩ :=
    pack_resources ep up rp sub flat (blocks_mirror E a t (mirror g))
      (cover E t g a) cap (total E t g a).le none (budget partner rate)
  have chosen := selected_image mem sub rep avoid old partners clean
  refine ⟨h,S.image a,chosen,distinct chosen.clean,?_⟩
  rw [card_image_iff.mpr ((rep_inj rep).mono old)]
  have l := Nat.mul_le_mul partner mass
  have u := Nat.mul_le_mul_left (6*K) count
  linarith

end ModularGame.Direct
