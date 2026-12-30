import ModularGame.Blocking.Stack

/-!
# Backwards decomposition with one live stack

Start at a positive exit and follow positive incoming links until
reaching a supply arc. The gate at the cursor is still unspent.
A move to the preceding gate decrements the current gate and link,
and transfers the live exit obligation to the new cursor.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking.Streaming
open Flow.Split

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {σ : Equiv.Perm G} {T : Finset G} {s g b : G → ℕ} {u : G × G → ℕ}
  {q r a : G}

theorem incoming (ok : Balance σ T s g b u) (live : 0 < b q) : 0 < g q := by
  rw [← ok.leave]
  omega

theorem heads (ok : Balance σ T s g b u) : (∑ v, b v)=(∑ v, s v) := by
  have total (f : G × G → G) : ∑ v, sumAt f u v=∑ e, u e := by
    unfold sumAt
    rw [sum_comm]
    simp
  have depart := sum_congr (s₁:=univ) rfl (fun v _ => ok.leave v)
  have enter := sum_congr (s₁:=univ) rfl (fun v _ => ok.enter v)
  rw [sum_add_distrib,total] at depart enter
  exact Nat.add_right_cancel (depart.trans enter.symm)

theorem prev (ok : Balance σ T s g b u) (live : 0 < b q) (off : ¬0<s q) :
    ∃ r a, σ.symm r+a=q ∧ 0 < u (r,a) := by
  have count := ok.enter q
  have gate := incoming ok live
  have need : sumAt (toVertex σ) u q ≠ 0 := by omega
  obtain ⟨⟨r,a⟩,_,edge⟩ := exists_ne_zero_of_sum_ne_zero need
  by_cases hit : toVertex σ (r,a)=q
  · exact ⟨r,a,hit,Nat.pos_of_ne_zero (by simpa only [ite_eq_left hit] using edge)⟩
  simp [hit] at edge

def move (b : G → ℕ) (q r v : G) := dec b q v + delta r v

theorem retreat (ok : Balance σ T s g b u) (live : 0 < b q)
    (fromEq : σ.symm r+a=q) (edge : 0 < u (r,a)) :
    Balance σ T s (dec g q) (move b q r) (dec u (r,a)) := by
  have hp := incoming ok live
  constructor
  · intro v
    have d := dec_eq hp v
    have e := sumAt_dec (toVertex σ) edge v
    change sumAt (toVertex σ) (dec u (r,a)) v + delta (σ.symm r+a) v = _ at e
    rw [fromEq] at e
    have := ok.enter v
    omega
  · intro v
    have d := dec_eq hp v
    have e := sumAt_dec Prod.fst edge v
    change sumAt Prod.fst (dec u (r,a)) v + delta r v = _ at e
    have := ok.leave v
    have := dec_eq live v
    unfold move
    omega
  intro e pos
  exact ok.allowed e (pos.trans_le (Nat.sub_le _ _))

def Simple (z : Journey T σ) := ∀ v, z.visits v ≤ 1

omit [Fintype G] in
theorem stop_simple (q : G) : Simple (Journey.stop (T:=T) (σ:=σ) q) := by
  intro v
  unfold Journey.visits delta
  split <;> omega

theorem Simple.space {z : Journey T σ} (h : Simple z) : z.length ≤ Fintype.card G := by
  rw [← z.visit_sum]
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using sum_le_sum
    (s:=univ) (fun v _ => h v)

inductive Update (z : Journey T σ) (r a : G) : Journey T σ → ℕ → Prop
  | push (allowed : a ∈ T) (fresh : z.visits r=0) :
      Update z r a (.step allowed z) 0
  | erase {y : Journey T σ} {p : ℕ} (pop : Pop z r y p) : Update z r a y p

omit [Fintype G] in
theorem update (z : Journey T σ) (r : G) (allowed : a ∈ T) :
    ∃ y p, Update z r a y p := by
  rcases Nat.eq_zero_or_pos (z.visits r) with fresh|hit
  · exact ⟨_,_,.push allowed fresh⟩
  obtain ⟨_,_,back⟩ := pop hit
  exact ⟨_,_,.erase back⟩

omit [Fintype G] in
theorem Update.bound {z y : Journey T σ} {p : ℕ} (h : Update z r a y p)
    (clean : Simple z) (edge : σ.symm r+a=z.start) :
    Simple y ∧ y.start=r ∧ y.finish=z.finish ∧ y.length+p ≤ z.length+1 ∧
      ∀ v, y.visits v ≤ z.visits v+delta r v := by
  cases h with
  | push allowed fresh =>
    have eq : σ (z.start-a)=r := by simp [← edge]
    refine ⟨?_,eq,rfl,le_rfl,?_⟩
    · intro v
      rw [Journey.visits,eq,delta]
      split
      · subst v; omega
      simpa using clean v
    intro v
    rw [Journey.visits,eq,add_comm]
  | erase back =>
    obtain ⟨first,last,bill,fewer⟩ := back.bound
    exact ⟨fun v => (fewer v).trans (clean v),first,last,by omega,
      fun v => (fewer v).trans (Nat.le_add_right _ _)⟩

end ModularGame.Blocking.Streaming
