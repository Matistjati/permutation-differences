import ModularGame.MarkGraph

/-!
# Sampling the second reflection

Sample an endpoint and partner before discarding self-marked
incidences. At least half the ordered draws give an axis with
many surviving candidates and a controlled conflict ratio.
-/
open Finset
noncomputable section
namespace ModularGame.Marks
open Endpoints

variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {E H S A : Finset G} {L : G → Finset G} {b B r : ℕ} {h : G}
  {C : Finset (G×G)}

def good (E H : Finset G) (L : G → Finset G) (C : Finset (G×G)) (r : ℕ) :=
  univ.filter fun h =>
    E.card * H.card ≤ 8 * Fintype.card G * (remain E H L h).card ∧
    (edges (graph E H L C h) (remain E H L h)).card ≤ 8*r*(remain E H L h).card

theorem axes_mass (small : ∀ w ∈ E, (L w).card ≤ b) (low : 4*b ≤ H.card) (rp : 0 < r)
    (bound : ∑ h, (edges (graph E H L C h) (remain E H L h)).card ≤ r*(E.card*H.card)) :
    E.card*H.card ≤ 2*∑ h ∈ good E H L C r, (eligible E H h).card := by
  let n := Fintype.card G
  let t := E.card * H.card
  let a := good E H L C r
  let f (h : G) := (eligible E H h).card
  let g (h : G) := (remain E H L h).card
  let z (h : G) := (edges (graph E H L C h) (remain E H L h)).card
  have term (h : G) (_ : h ∈ univ) :
      8*n*r*g h ≤ 8*n*r*(if h ∈ a then f h else 0) + r*t + n*z h := by
    by_cases ok : h ∈ a
    · rw [ite_eq_left ok]
      have le : g h ≤ f h := card_le_card sdiff_subset
      exact (Nat.mul_le_mul_left _ le).trans (by omega)
    rw [ite_eq_right ok]
    by_cases size : t ≤ 8*n*g h
    · have bad : ¬ z h ≤ 8*r*g h :=
        fun e => ok (mem_filter.mpr ⟨mem_univ _,size,e⟩)
      have hi := Nat.mul_le_mul_left n (Nat.le_of_not_ge bad)
      linarith only [hi,Nat.zero_le (r*t)]
    have hi := Nat.mul_le_mul_left r (Nat.le_of_not_ge size)
    linarith only [hi,Nat.zero_le (n*z h)]
  have all := sum_le_sum term
  have ea : univ.filter (fun h => h ∈ a) = a := by ext; simp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,ea,
    sum_const,smul_eq_mul,card_univ,← mul_sum (a:=n)] at all
  have mass : 3*t ≤ 4*∑ h, g h := survivors small low
  have cost : ∑ h, z h ≤ r*t := bound
  have pn : 0 < n := Fintype.card_pos
  change t ≤ 2*∑ h ∈ a, f h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) pn) rp)
  change 8*n*r*(∑ h, g h) ≤
    8*n*r*(∑ h ∈ a, f h) + n*(r*t) + n*(∑ h, z h) at all
  linarith only [all,Nat.mul_le_mul_left n cost,Nat.mul_le_mul_left (2*n*r) mass]

theorem draws (small : ∀ w ∈ E, (L w).card ≤ b) (low : 4*b ≤ H.card) (rp : 0 < r)
    (bound : ∑ h, (edges (graph E H L C h) (remain E H L h)).card ≤ r*(E.card*H.card)) :
    E.card*H.card ≤ 2*((E ×ˢ H).filter (fun p => p.1 + p.2 ∈ good E H L C r)).card := by
  have e := sum_fiberwise_eq_sum_filter (E ×ˢ H) (good E H L C r)
    (fun p => p.1+p.2) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,fiber] at e
  rw [← e]
  exact axes_mass small low rp bound

theorem positive (ep : 0 < E.card) (hp : 0 < H.card) (axis : h ∈ good E H L C r) :
    0 < (remain E H L h).card :=
  Nat.pos_of_mul_pos_left ((Nat.mul_pos ep hp).trans_le (mem_filter.mp axis).2.1)

theorem packed_size (ep : 0 < E.card) (hp : 0 < H.card)
    (axis : h ∈ good E H L C r)
    (pre : A ∈ goodPrefixes (remain E H L h) (graph E H L C h))
    (run : Scan (graph E H L C h) A S) :
    E.card * H.card ≤ 512 * Fintype.card G * (1+8*r) * S.card := by
  let n := (remain E H L h).card
  let c := (edges (graph E H L C h) (remain E H L h)).card
  let z := width n c
  have p := positive ep hp axis
  have lo : n*n ≤ 32*(n+c)*z := width_lower p c
  have hi : c ≤ 8*r*n := (mem_filter.mp axis).2.2
  have est : n ≤ 32*(1+8*r)*z := by
    apply Nat.le_of_mul_le_mul_left _ p
    have e := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 32 (Nat.add_le_add_left hi n))
    change n*n ≤ n*(32*(1+8*r)*z)
    linarith
  have zle : z ≤ 2*S.card := good_scan pre run
  have size : E.card * H.card ≤ 8 * Fintype.card G * n := (mem_filter.mp axis).2.1
  apply size.trans
  apply (Nat.mul_le_mul_left _ est).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ zle)).trans
  exact le_of_eq (by ring)

end ModularGame.Marks
