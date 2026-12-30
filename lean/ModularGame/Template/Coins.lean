import ModularGame.Template.Supply
import ModularGame.Template.Law

/-!
# Realising the hit probability with five independent uniform draws
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Template
open Hierarchy
universe u

variable {G : Type u} [Fintype G] [DecidableEq G] [AddCommGroup G]
  {P : Problem G} {M : State G} {X B : Finset G}

structure Ready (P : Problem G) (M : State G) (X : Finset G) : Prop where
  ok : Within P M
  held : Held P M X
  size : X.card = P.p

abbrev Seed (P : Problem G) (M : State G) := Sample (Fin (quota P M)) G
abbrev Toss (P : Problem G) (M : State G) := Fin (quota P M) × ℕ × G × G × G

def faces (P : Problem G) (M : State G) (B X : Finset G) :=
  (univ : Finset (Fin (quota P M))) ×ˢ range P.D ×ˢ B ×ˢ X ×ˢ unused M

def roll (P : Problem G) (M : State G) (x : Words P M) : Toss P M → Seed P M
  | (i,j,v,y,z) => (((i,origin M.σ (x i) P.D j v),y),z)

theorem face_count (P : Problem G) (M : State G) (B X : Finset G) :
    (faces P M B X).card = Fintype.card (Fin (quota P M))*(P.D*B.card)*X.card*(unused M).card := by
  simp only [faces,card_product,card_univ,card_range,mul_assoc]

theorem face_pos (q : Ready P M X) (alive : P.L < M.error P.g) (t : Targets P M B) :
    0 < (faces P M B X).card := by
  rw [face_count,Fintype.card_fin,q.size,unused_card]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (quota_bounds alive).1
    (Nat.mul_pos P.dp (t.positive alive))) P.poolPos) (P.positive.trans_le q.ok.low)

def prize (P : Problem G) (M : State G) (B X : Finset G) (x : Words P M) :=
  Hit M P.g B X x P.D (quota P M) P.W P.A P.w

theorem winning_faces (q : Ready P M X) (alive : P.L < M.error P.g)
    (t : Targets P M B) {x : Words P M} (s : Stock M P.g X P.D x)
    (prep : Prepared (unused M) X P.W) :
    (faces P M B X).card ≤ 16*P.w*
      ((faces P M B X).filter (fun a => prize P M B X x (roll P M x a))).card := by
  let f (z : Seed P M) : ℕ := if prize P M B X x z then 1 else 0
  have eq : ((faces P M B X).filter (fun a => prize P M B X x (roll P M x a))).card =
      sumWeight (visits M.σ x P.D B)
        (winning M P.g B X x P.D (quota P M) P.W P.A P.w) := by
    rw [card_filter]
    change (∑ a ∈ faces P M B X, f (roll P M x a)) = _
    simp only [faces,sum_product,roll]
    rw [draw_law M.σ x P.D B X (unused M) f,sumWeight,winning,sum_filter]
    apply sum_congr rfl
    intro a _
    unfold f prize
    split <;> simp_all only [mul_one,mul_zero]
  rw [eq,face_count]
  exact (inputs q.ok alive t q.size s prep).success

def sample {B X : Finset G} (x : Words P M)
    (pos : 0 < (faces P M B X).card) : Law (Seed P M) :=
  .draw _ _ pos (fun a => .atom (roll P M x a))

@[simp] theorem sample_cost {x : Words P M} {pos : 0 < (faces P M B X).card} :
    (sample x pos).cost = 0 := by simp [sample,Law.cost]

theorem chance (q : Ready P M X) (alive : P.L < M.error P.g)
    (t : Targets P M B) {x : Words P M} (s : Stock M P.g X P.D x)
    (prep : Prepared (unused M) X P.W) :
    1 ≤ (16*P.w:ℝ)*(sample x (face_pos q alive t)).prob (prize P M B X x) := by
  have pos := face_pos q alive t
  unfold Law.prob sample
  simp only [Law.mean,sum_boole]
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr pos),one_mul]
  exact_mod_cast winning_faces q alive t s prep

end ModularGame.Template
