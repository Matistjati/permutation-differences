import ModularGame.Long.Board

/-!
# Numerical budget for the long-walk packing

Write N for the original number of packets and m for
the number of free sources. The parameter p bounds
the rescaled losses from marks, flatness, tag load
and pair weights.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Endpoints

def radius (B c p : ℕ) := (32*(B+1) + 2*c + 12)*p

def factor (B c p : ℕ) := 32*(B+1)*512*(1+8*radius B c p)

variable {n m N j e s A b B c d p k L : ℕ}

theorem graph_budget (coverage : N ≤ 32*(B+1)*e) (maximal : e ≤ N)
    (tags : d*m ≤ p*n) (flat : A ≤ p*m) (marks : N*b ≤ p*n) (pairs : k ≤ p*(N*m)) :
    Marks.cost n m e A d c k b ≤ n * (radius B c p * (e*m)) := by
  have t := Nat.mul_le_mul_right (m*(c*e)) tags
  have f := Nat.mul_le_mul_right (n*(c*e)) flat
  have g := Nat.mul_le_mul_right (n*e) flat
  have h := Nat.mul_le_mul_right (e*m) ((Nat.mul_le_mul_right b maximal).trans marks)
  have q := Nat.mul_le_mul_left n (pairs.trans
    (Nat.mul_le_mul_left p (Nat.mul_le_mul_right m coverage)))
  unfold Marks.cost Endpoints.allowance radius
  linarith only [t,f,g,h,q]

theorem lower_gain (pos : 0 < n) (enough : n ≤ N*L)
    (coverage : N ≤ 32*(B+1)*e)
    (pack : e*m ≤ 512*n*(1+8*radius B c p)*s) : m ≤ factor B c p*L*s := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have lo := Nat.mul_le_mul_right m (enough.trans (Nat.mul_le_mul_right _ coverage))
  have hi := Nat.mul_le_mul_left (32*(B+1)*L) pack
  unfold factor
  linarith only [lo,hi]

theorem factor_one (B c p : ℕ) : 1 ≤ factor B c p := by
  change 0 < factor B c p
  unfold factor
  positivity

theorem limit_size {G : Type*} (S : Finset G) (cap : m ≤ L*j) (gain : m ≤ factor B c p*L*S.card) :
    ∃ T ⊆ S, T.card ≤ j ∧ m ≤ factor B c p*L*T.card := by
  by_cases small : S.card ≤ j
  · exact ⟨S,Subset.rfl,small,gain⟩
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (not_le.mp small).le
  refine ⟨T,sub,sz.le,?_⟩
  rw [sz,mul_assoc]
  exact cap.trans (Nat.le_mul_of_pos_left _ (factor_one B c p))

structure Budget (n m N A b B c d p L : ℕ) : Prop where
  many : 0 < N
  positive : 0 < p
  free : 0 < m
  enough : n ≤ N*L
  low : 4*b ≤ m
  tags : d*m ≤ p*n
  flat : A ≤ p*m
  marks : N*b ≤ p*n

variable {J V G : Type*} [DecidableEq G] [DecidableEq V] [DecidableEq J]
  [Fintype J] [Fintype G] [Fintype V] [AddCommGroup G]
  {Z H : Finset G} {seen marks : J → Finset G} {u : J → G}
  {tags : J → Finset V} {z : Append.Draw J Z} {K : ℕ}

theorem accounting (bud : Budget (Fintype.card G) H.card N A b B c d p L)
    (flat : ∀ χ ≠ 0, ‖spectrum H χ‖^2 ≤ A)
    (low : ∀ i, (marks i).card ≤ b)
    (cap : ∀ v, (crowd tags v).card ≤ d) (small : ∀ i, (tags i).card ≤ c)
    (zp : 0 < Z.card) (many : N ≤ 8*Fintype.card J) (bound : Fintype.card J ≤ N)
    (room : 4*(volume seen*K) ≤ Z.card*(p*(N*H.card)))
    (app : Appended H Z u (clash seen) B K d z)
    (r : G → J) (rep : ∀ w ∈ Append.support (Append.endpoint u z), Append.endpoint u z (r w) = w) :
    let E := Append.support (Append.endpoint u z)
    0 < E.card ∧ N ≤ 32*(B+1)*E.card ∧
    3/8 ≤ packRate E H (marks ∘ r) (sharing E r tags (clash seen)) (radius B c p) := by
  let E := Append.support (Append.endpoint u z)
  have cov : N ≤ 32*(B+1)*E.card := by
    have le : Fintype.card J ≤ 4*(B+1)*E.card := app.1
    linarith only [many,le]
  have ep := Nat.pos_of_mul_pos_left (bud.many.trans_le cov)
  have hi : E.card ≤ N := card_image_le.trans (card_univ.trans_le bound)
  have score : Append.score H u (clash seen) z ≤ p*(N*H.card) := by
    apply Nat.le_of_mul_le_mul_left _ zp
    exact app.2.1.trans ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right K
      (clash_bound seen))).trans room)
  have rp : 0 < radius B c p := by unfold radius; have := bud.positive; positivity
  exact ⟨ep,cov,board rep ep bud.free rp flat low bud.low cap small score
    (graph_budget cov hi bud.tags bud.flat bud.marks le_rfl)⟩

end ModularGame.Long
