import ModularGame.Allocation

/-!
# Representatives of distinct endpoints

Choose one indexed path per endpoint. Split the starting holes into
two nearly equal groups and retain the larger set of representatives.
The other group supplies partners for a common reflection.
-/
open Finset
noncomputable section
namespace ModularGame.Append
open Endpoints
variable {J G : Type*} [DecidableEq G] {E H U : Finset G}

theorem divide (two : 2 ≤ H.card) (E : Finset G) (t : G → G) :
    ∃ U ⊆ H, H.card ≤ 3*U.card ∧
      ∃ V ⊆ E, E.card ≤ 2*V.card ∧ ∀ a ∈ V, t a ∉ U := by
  obtain ⟨W,sub,sz⟩ := exists_subset_card_eq (show H.card/2 ≤ H.card by omega)
  have size := card_sdiff_add_card_eq_card sub
  have count := card_filter_add_card_filter_not (s:=E) (fun a => t a ∈ W)
  by_cases majority : E.card ≤ 2*(E.filter (fun a => t a ∈ W)).card
  · exact ⟨H \ W,sdiff_subset,by omega,_,filter_subset _ _,majority,
      fun a ha bad => (mem_sdiff.mp bad).2 (mem_filter.mp ha).2⟩
  · exact ⟨W,sub,by omega,E.filter (fun a => t a ∉ W),filter_subset _ _,by omega,
      fun a ha => (mem_filter.mp ha).2⟩

variable [Fintype J] {f t : J → G} {r : G → J} {d : ℕ}

theorem restrict_support (two : 2 ≤ H.card) [Nonempty J] (f : J → G)
    (t : J → G) :
    ∃ U ⊆ H, H.card ≤ 3*U.card ∧ ∃ (E : Finset G) (r : G → J),
      (support f).card ≤ 2*E.card ∧ (∀ a ∈ E, f (r a) = a) ∧
      ∀ a ∈ E, t (r a) ∉ U := by
  let r := Function.invFun f
  obtain ⟨U,sub,sz,E,he,large,apart⟩ :=
    divide two (support f) (fun a => t (r a))
  refine ⟨U,sub,sz,E,r,large,?_,apart⟩
  intro a ha
  obtain ⟨i,_,e⟩ := mem_image.mp (he ha)
  exact Function.invFun_eq ⟨i,e⟩

omit [Fintype J] [DecidableEq G] in
theorem rep_inj (rep : ∀ a ∈ E, f (r a) = a) : Set.InjOn r (↑E : Set G) :=
  fun a ha b hb e => (rep a ha).symm.trans ((congrArg f e).trans (rep b hb))

def resource (E : Finset G) (t : J → G) (r : G → J) (v : G) :=
  E.filter (fun a => t (r a) = v)

theorem resource_cap (rep : ∀ a ∈ E, f (r a) = a) (cap : ∀ v, load t v ≤ d) (v : G) :
    (resource E t r v).card ≤ d := by
  apply le_trans _ (cap v)
  apply card_le_card_of_injOn r
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · exact (rep_inj rep).mono (filter_subset _ _)

omit [Fintype J] in
theorem resource_total (E : Finset G) (mem : ∀ i, t i ∈ H) (r : G → J) :
    ∑ v ∈ H, (resource E t r v).card = E.card := by
  have e := sum_fiberwise_eq_sum_filter E H (fun a => t (r a)) (fun _ => (1:ℕ))
  rw [filter_true_of_mem (fun a _ => mem (r a))] at e
  simpa only [resource,sum_const,smul_eq_mul,mul_one] using e

variable [DecidableEq J] {X : Finset (J × J)}

def extra (E : Finset G) (r : G → J) (X : Finset (J × J)) :=
  E.offDiag.filter (fun e => (r e.1,r e.2) ∈ X)

def blocks (E : Finset G) (r : G → J) (t : J → G) (X : Finset (J × J)) :=
  extra E r X ∪ E.offDiag.filter (fun e => t (r e.1) = t (r e.2))

omit [Fintype J] in
theorem blocks_cover (E : Finset G) (r : G → J) (mem : ∀ i, t i ∈ H) (X : Finset (J × J)) :
    Covered E (blocks E r t X) (extra E r X) H (resource E t r) := by
  intro a ha b hb h
  rcases mem_union.mp h with left | right
  · exact Or.inl left
  · exact Or.inr ⟨_,mem (r b),mem_filter.mpr ⟨ha,(mem_filter.mp right).2⟩,
      mem_filter.mpr ⟨hb,rfl⟩⟩

omit [Fintype J] in
theorem blocks_mirror (E : Finset G) (r : G → J) (t : J → G) (symm : Mirror X) :
    Mirror (blocks E r t X) := by
  intro a b h
  rcases mem_union.mp h with left | right
  · obtain ⟨off,hit⟩ := mem_filter.mp left
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp off
    exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,ne.symm⟩,symm _ _ hit⟩)
  · obtain ⟨off,hit⟩ := mem_filter.mp right
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp off
    exact mem_union_right _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,ne.symm⟩,hit.symm⟩)

variable [AddCommGroup G] [Fintype G] {D : Finset G} {x : Draw J D}

omit [Fintype J] in
theorem extra_bound (sub : U ⊆ H) (rep : ∀ a ∈ E, endpoint f x (r a) = a)
    (X : Finset (J × J)) :
    ∑ h, (edges (extra E r X) (eligible E U h)).card ≤ score H f X x := by
  let C := extra E r X
  let p (e : G × G) := (r e.1,r e.2)
  have eq (h : G) : (edges C (eligible E U h)).card =
      ∑ e ∈ edges C E, if e ∈ (eligible E U h).offDiag then 1 else 0 :=
    edge_sum C (filter_subset _ _)
  have pre (e : G × G) (he : e ∈ edges C E) :
      endpoint f x (p e).1 = e.1 ∧ endpoint f x (p e).2 = e.2 := by
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_inter.mp he).2
    exact ⟨rep _ ha,rep _ hb⟩
  have inj : Set.InjOn p (↑(edges C E) : Set (G × G)) := by
    intro a ha b hb hit
    obtain ⟨e,g⟩ := pre a ha
    rw [hit] at e g
    exact Prod.ext (e.symm.trans (pre b hb).1) (g.symm.trans (pre b hb).2)
  have maps : (edges C E).image p ⊆ X := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp (mem_inter.mp ha).1).2
  change (∑ h, (edges C (eligible E U h)).card) ≤ ∑ e ∈ X, pairWeight H f x e
  simp only [eq]
  rw [sum_comm]
  apply sum_le_sum_of_injOn p inj maps _ (fun _ _ _ => Nat.zero_le _)
  intro e he
  rw [sum_boole,Nat.cast_id,pairWeight,(pre e he).1,(pre e he).2,
    overlap0,ite_eq_right (sub_ne_zero.mpr (mem_offDiag.mp (mem_inter.mp he).2).2.2)]
  exact simultaneous_pair sub _ _ E

end ModularGame.Append
