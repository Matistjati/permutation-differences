import ModularGame.Representatives

/-!
# Quantitative selection after appending labels

One resource per endpoint records its starting hole. Other conflicts
are counted using their total simultaneous eligibility from the
appended labels. The rate condition is expressed in integers and
contains no data from the particular sampled endpoints.
-/
open Finset
noncomputable section
namespace ModularGame.Append
open Endpoints

def Enough (n m d R B C K A r : ℕ) :=
  3*(44*n*(1+B)*C^2*K + d*(d*R*m^2+A*n)) ≤ d*n*r*m

theorem pack_budget {n m d R B C K A r e u F k : ℕ}
    (dp : 0 < d) (mass : F ≤ 11*(1+B)*e) (partner : m ≤ 3*u)
    (extra : d*k ≤ 4*F*C^2*K) (rate : Enough n m d R B C K A r) :
    allowance n m e A (d*R) 1 k ≤ n*(r*(e*u)) := by
  let Z := 44*n*(1+B)*C^2*K + d*(d*R*m^2+A*n)
  have x : d*k ≤ 44*(1+B)*C^2*K*e := by
    have le := Nat.mul_le_mul_right (4*C^2*K) mass
    linarith
  have y : 3*Z ≤ d*n*r*(3*u) := rate.trans (Nat.mul_le_mul_left _ partner)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3) dp)
  have a := Nat.mul_le_mul_left n x
  have b := Nat.mul_le_mul_right e y
  unfold Z at b
  unfold allowance
  linarith

theorem selected_size {n m B r e u F z : ℕ}
    (mass : F ≤ 11*(1+B)*e) (partner : m ≤ 3*u)
    (count : e*u ≤ 256*n*(1+4*r)*z) :
    m*F ≤ 8448*n*(1+B)*(1+4*r)*z := by
  have x := Nat.mul_le_mul partner mass
  have y := Nat.mul_le_mul_left (33*(1+B)) count
  linarith

variable {J G : Type*} [DecidableEq G] [AddCommGroup G]
  {H U E D : Finset G} {X : Finset (J × J)} {t f g : J → G}
  {R B C K A r F : ℕ} {a : G → J} {S : Finset G} {h : G}

structure Selected (H : Finset G) (f t : J → G) (X : Finset (J × J))
    (h : G) (W : Finset J) : Prop where
  starts : ∀ i ∈ W, t i ∈ H
  partners : ∀ i ∈ W, h-f i ∈ H
  apart : ∀ i ∈ W, ∀ j ∈ W, t i ≠ h-f j
  distinct : Set.InjOn t (↑W : Set J)
  other : Set.InjOn (fun i => h-f i) (↑W : Set J)
  clean : (↑W : Set J).Pairwise (fun i j => (i,j) ∉ X)

variable [DecidableEq J]

theorem selected_image (mem : ∀ i, t i ∈ H) (sub : U ⊆ H)
    (rep : ∀ v ∈ E, f (a v) = v) (avoid : ∀ v ∈ E, t (a v) ∉ U)
    (old : S ⊆ E) (partners : ∀ w ∈ S, h-w ∈ U)
    (clean : (↑S : Set G).Pairwise (fun i j => (i,j) ∉ blocks E a t X)) :
    Selected H f t X h (S.image a) := by
  have outside (i : J) (hi : i ∈ S.image a) : t i ∉ U := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact avoid _ (old hv)
  have inU (i : J) (hi : i ∈ S.image a) : h-f i ∈ U := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rw [rep v (old hv)]
    exact partners _ hv
  refine ⟨fun i _ => mem i,fun i hi => sub (inU i hi),?_,?_,?_,?_⟩
  · exact fun i hi j hj eq => outside i hi (eq.symm ▸ inU j hj)
  · intro i hi j hj eq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    by_cases ne : v = w
    · exact congrArg a ne
    · exact (clean hv hw ne (mem_union_right _ (mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨old hv,old hw,ne⟩,eq⟩))).elim
  · intro i hi j hj eq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    change h - f (a v) = h - f (a w) at eq
    rw [rep _ (old hv),rep _ (old hw)] at eq
    exact congrArg a (sub_right_inj.mp eq)
  · intro i hi j hj ne edge
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    have diff : v ≠ w := fun e => ne (congrArg a e)
    exact clean hv hw diff (mem_union_left _ (mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨old hv,old hw,diff⟩,edge⟩))

variable [Fintype J] [Fintype G] {x : Draw J D}

theorem selection (two : 2 ≤ H.card) (dp : 0 < D.card) (fp : 0 < F)
    (many : 3*F ≤ 4*Fintype.card J)
    (mem : ∀ i, t i ∈ H) (cap : ∀ v, load t v ≤ D.card * R)
    (symm : Mirror X) (conf : X.card ≤ F*C^2)
    (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum H χ‖^2 ≤ A)
    (rp : 0 < r) (rate : Enough (Fintype.card G) H.card D.card R B C K A r)
    (good : x ∈ goodDraws H D g X B K) :
    ∃ (h : G) (W : Finset J), Selected H (endpoint g x) t X h W ∧
      H.card*F ≤ 8448*Fintype.card G*(1+B)*(1+4*r)*W.card := by
  let : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨U,sub,partner,E,a,large,rep,avoid⟩ :=
    restrict_support two (endpoint g x) t
  obtain ⟨collide,scoreBound⟩ := (mem_filter.mp good).2
  have enough := support_size collide
  have mass : F ≤ 11 * (1+B) * E.card := by
    have e := Nat.mul_le_mul_left (4*(1+B)) large
    have zero := Nat.zero_le ((1+B)*E.card)
    linarith
  have ep : 0 < E.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at mass
    omega
  have up : 0 < U.card := by omega
  have extraBound : D.card * score H g X x ≤ 4*F*C^2*K := by
    have e := Nat.mul_le_mul_right K conf
    linarith
  have allowanceBound := pack_budget dp mass partner extraBound rate
  have total : ∑ v ∈ H, (resource E t a v).card ≤ 1 * E.card :=
    by rw [resource_total E mem a,one_mul]
  have resourceBound (v : G) (_ : v ∈ H) :=
    resource_cap rep cap v
  obtain ⟨_,h,S,_,old,partners,_,clean,count⟩ :=
    pack_resources ep up rp sub flat (blocks_mirror E a t symm)
      (blocks_cover E a mem X) resourceBound total (extra_bound sub rep X) allowanceBound
  refine ⟨h,S.image a,selected_image mem sub rep avoid old partners clean,?_⟩
  rw [card_image_iff.mpr ((rep_inj rep).mono old)]
  exact selected_size mass partner count

end ModularGame.Append
