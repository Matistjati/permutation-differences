import ModularGame.Prefixes

/-!
# Choosing a common reflection for endpoint packing

The probability law of the axis is represented by its exact multiplicities
under uniform choices of an endpoint and partner. We first work with any
global upper bound on the number of conflicts over all reflections.
-/
open Finset
noncomputable section
namespace ModularGame.Endpoints
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
  {E U : Finset G} {C : Finset (G×G)} {h : G} {r : ℕ}

def eligible (E U : Finset G) (h : G) := E.filter (fun w => h-w ∈ U)

theorem mem_eligible {w : G} : w ∈ eligible E U h ↔ w ∈ E ∧ h-w ∈ U := mem_filter

theorem fiber (E U : Finset G) (h : G) :
    ((E ×ˢ U).filter (fun p => p.1 + p.2 = h)).card = (eligible E U h).card := by
  let S := (E ×ˢ U).filter (fun p => p.1 + p.2 = h)
  have eq : S.image Prod.fst = eligible E U h := by
    ext w
    constructor
    · intro hw
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hw
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      apply mem_eligible.mpr
      exact ⟨ha,by rw [← e,add_sub_cancel_left]; exact hb⟩
    · intro hw
      obtain ⟨ha,hb⟩ := mem_eligible.mp hw
      exact mem_image.mpr ⟨(w,h-w), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,
        by change w+(h-w)=h; abel⟩,rfl⟩
  have inj : Set.InjOn (Prod.fst : G × G → G) (↑S : Set (G × G)) := by
    rintro ⟨a,b⟩ h1 ⟨a',b'⟩ h2 e
    have e1 : a+b=h := (mem_filter.mp h1).2
    have e2 : a'+b'=h := (mem_filter.mp h2).2
    change a = a' at e
    subst a'
    rw [add_left_cancel (e1.trans e2.symm)]
  rw [← eq,card_image_iff.mpr inj]

variable [Fintype G]

theorem total (E U : Finset G) :
    ∑ h, (eligible E U h).card = E.card * U.card := by
  simp only [← fiber]
  have e := sum_fiberwise (E ×ˢ U) (fun p => p.1+p.2) (fun _ => (1:ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,card_product] using e

def axes (E U : Finset G) (C : Finset (G×G)) (r : ℕ) :=
  univ.filter fun h =>
    E.card * U.card ≤ 4 * Fintype.card G * (eligible E U h).card ∧
    (edges C (eligible E U h)).card ≤ 4 * r * (eligible E U h).card

/-- At least half the ordered draws land on an axis with both
sufficiently many eligible candidates and a controlled conflict ratio. -/
theorem axes_mass (E U : Finset G) (C : Finset (G×G)) (rp : 0 < r)
    (bound : ∑ h, (edges C (eligible E U h)).card ≤ r * (E.card*U.card)) :
    E.card * U.card ≤ 2 * ∑ h ∈ axes E U C r, (eligible E U h).card := by
  let n := Fintype.card G
  let t := E.card * U.card
  let a := axes E U C r
  let f (h : G) := (eligible E U h).card
  let g (h : G) := (edges C (eligible E U h)).card
  have term (h : G) (_ : h ∈ univ) :
      4*n*r*f h ≤ 4*n*r*(if h ∈ a then f h else 0) + r*t + n*g h := by
    by_cases good : h ∈ a
    · rw [ite_eq_left good]; omega
    · rw [ite_eq_right good]
      by_cases size : t ≤ 4*n*f h
      · have bad : ¬ g h ≤ 4*r*f h :=
          fun e => good (mem_filter.mpr ⟨mem_univ _,size,e⟩)
        have hi := Nat.mul_le_mul_left n (Nat.le_of_not_ge bad)
        linarith [Nat.zero_le (r*t)]
      · have hi := Nat.mul_le_mul_left r (Nat.le_of_not_ge size)
        linarith [Nat.zero_le (n*g h)]
  have all := sum_le_sum term
  have ea : univ.filter (fun h => h ∈ a) = a := by ext; simp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,ea,
    sum_const,smul_eq_mul,card_univ,← mul_sum (a:=n)] at all
  have mass : ∑ h, f h = t := total E U
  rw [mass] at all
  have cost : ∑ h, g h ≤ r*t := bound
  have pn : 0 < n := Fintype.card_pos
  change t ≤ 2 * ∑ h ∈ a, f h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) pn) rp)
  change 4*n*r*t ≤ 4*n*r*(∑ h ∈ a, f h) + n*(r*t) + n*(∑ h, g h) at all
  linarith [Nat.mul_le_mul_left n cost]

theorem axes_draws (E U : Finset G) (C : Finset (G×G)) (rp : 0 < r)
    (bound : ∑ h, (edges C (eligible E U h)).card ≤ r * (E.card*U.card)) :
    E.card * U.card ≤ 2 * ((E ×ˢ U).filter (fun p => p.1 + p.2 ∈ axes E U C r)).card := by
  have e := sum_fiberwise_eq_sum_filter (E ×ˢ U) (axes E U C r)
    (fun p => p.1 + p.2) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,fiber] at e
  rw [← e]
  exact axes_mass E U C rp bound

theorem axis_pos (ep : 0 < E.card) (up : 0 < U.card) (good : h ∈ axes E U C r) :
    0 < (eligible E U h).card := by
  have e := lt_of_lt_of_le (Nat.mul_pos ep up) (mem_filter.mp good).2.1
  exact Nat.pos_of_mul_pos_left e

theorem packed_size {P S : Finset G} (ep : 0 < E.card) (up : 0 < U.card)
    (good : h ∈ axes E U C r) (pre : P ∈ goodPrefixes (eligible E U h) C)
    (run : Scan C P S) :
    E.card * U.card ≤ 256 * Fintype.card G * (1+4*r) * S.card := by
  let n := (eligible E U h).card
  let c := (edges C (eligible E U h)).card
  let z := width n c
  have p := axis_pos ep up good
  have low : n*n ≤ 32*(n+c)*z := width_lower p c
  have hi : c ≤ 4*r*n := (mem_filter.mp good).2.2
  have est : n ≤ 32*(1+4*r)*z := by
    apply Nat.le_of_mul_le_mul_left _ p
    have e := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 32 (Nat.add_le_add_left hi n))
    change n*n ≤ n*(32*(1+4*r)*z)
    linarith
  have zle : z ≤ 2*S.card := good_scan pre run
  have size : E.card * U.card ≤ 4 * Fintype.card G * n := (mem_filter.mp good).2.1
  apply size.trans
  apply (Nat.mul_le_mul_left _ est).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ zle)).trans
  exact le_of_eq (by ring)

theorem pack (ep : 0 < E.card) (up : 0 < U.card) (rp : 0 < r)
    (mirror : Mirror C)
    (bound : ∑ h, (edges C (eligible E U h)).card ≤ r * (E.card*U.card)) :
    ∃ (h : G) (S : Finset G), Scan C (eligible E U h) S ∧ S ⊆ E ∧
      (∀ w ∈ S, h-w ∈ U) ∧ Set.InjOn (fun w => h-w) ↑S ∧
      (↑S : Set G).Pairwise (fun a b => (a,b) ∉ C) ∧
      E.card * U.card ≤ 256 * Fintype.card G * (1+4*r) * S.card := by
  have axesPos := lt_of_lt_of_le (Nat.mul_pos ep up) (axes_draws E U C rp bound)
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left axesPos)
  let h := p.1 + p.2
  have good : h ∈ axes E U C r := (mem_filter.mp hp).2
  have pos := axis_pos ep up good
  let A := eligible E U h
  have zle : takeSize A C ≤ A.card := width_le pos _
  have subPos := card_pos.mpr (powersetCard_nonempty.mpr zle)
  have enough := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 3) subPos)
    (prefix_probability A C pos)
  obtain ⟨P,pre⟩ := card_pos.mp (Nat.pos_of_mul_pos_left enough)
  have sub : P ⊆ A := (mem_powersetCard.mp (mem_filter.mp pre).1).1
  obtain ⟨T,run⟩ := scan_exists C P
  obtain ⟨S,keep,scan⟩ := run.more A
  rw [union_eq_left.mpr sub] at scan
  exact ⟨h,S,scan, fun w hw => (mem_eligible.mp (scan.sub hw)).1,
    fun w hw => (mem_eligible.mp (scan.sub hw)).2,
    fun _ _ _ _ eq => sub_right_inj.mp eq, scan.clean mirror,
    (packed_size ep up good pre run).trans (Nat.mul_le_mul_left _ (card_le_card keep))⟩

end ModularGame.Endpoints
