import ModularGame.Expected.Bounds
import ModularGame.Expected.Split

/-!
# The composite process at the fourth-root scale

The frequent case includes the initial scan allowance. The other
case pays for every trial and adds a uniform allowance for completing
a matching at the prescribed stopping point, only on paths that reach it.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Expected

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M : Matching I G} {x : I → G} {Z : Finset I}
  {w L : ℕ} {a b : I ≃ G} {c : ℝ} {cost done : ℕ → ℝ}

def allowance (n L : ℕ) := (↑(tail n L*n:ℕ):ℝ)

inductive Run (x : I → G) (L w : ℕ) :
    (I ≃ G) → (I ≃ G) → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | frequent {P : Hierarchy.Profile G L} {d : G} {a b : I ≃ G} {z : ℕ}
      {c : ℝ} {cost done : ℕ → ℝ}
      (counts : P.f = freq univ x) (inside : d ∈ P.Y)
      (run : Hierarchy.Process P x w (Fintype.card G) (Hierarchy.start d) c cost done)
      (route : Hierarchy.Route P x w (Fintype.card G) (Hierarchy.start d) a b z) :
      Run x L w a b (↑(Fintype.card G*w:ℕ)+c)
        (fun t => ↑(Fintype.card G*w:ℕ)+cost t) done
  | light {Z : Finset I} {M : Matching I G} {a b : I ≃ G} {z : ℕ}
      {c : ℝ} {cost done : ℕ → ℝ}
      (many : Fintype.card G ≤ 2*Z.card) (cap : ∀ v, freq Z x v ≤ min (L^2) Z.card)
      (run : Partial.Process x Z w (min (L^2) Z.card) L (tail (Fintype.card G) L)
        (Matching.empty I G) c cost done)
      (route : Partial.Route x Z w (min (L^2) Z.card) L (tail (Fintype.card G) L)
        (Matching.empty I G) M)
      (complete : Support.Finished M x a b z) :
      Run x L w a b (c + allowance (Fintype.card G) L)
        (fun t => cost t + done t * allowance (Fintype.card G) L) done

theorem Run.result (run : Run x L w a b c cost done) : ∀ i, x i = a i + b i := by
  cases run with
  | frequent _ _ _ route => exact route.result
  | light _ _ _ _ complete => exact complete.1

theorem Run.tends (run : Run x L w a b c cost done) (size : Fintype.card I = Fintype.card G) :
    Tendsto cost atTop (nhds c) ∧ Tendsto done atTop (nhds 1) := by
  cases run with
  | frequent _ _ first _ => exact ⟨first.tends.1.const_add _,first.tends.2⟩
  | light _ cap first _ _ =>
    have lim := first.tends size cap
    exact ⟨by simpa only [one_mul] using lim.1.add (lim.2.mul_const (allowance (Fintype.card G) L)),
      lim.2⟩

theorem Run.bound (run : Run x L w a b c cost done) (size : Fintype.card I = Fintype.card G)
    (lp : 0 < L) (big : Fintype.card G < 2^w) (lo : 16 ≤ w) :
    c ≤ budget (Fintype.card G) L w := by
  have wp : 0 < w := by omega
  cases run with
  | @frequent P d a b z _ _ _ _ inside first _ =>
    have bound := (add_le_add le_rfl (first.bound wp big le_rfl
      (Hierarchy.initial (P:=P) inside))).trans (Hierarchy.initial_bound P d wp big)
    exact bound.trans (Nat.cast_le.mpr (frequent_bound lo))
  | @light Z M a b z _ _ _ many cap first _ _ =>
    have pop := (card_le_univ Z).trans size.le
    have s := setting Fintype.card_pos lp big lo pop many
    have paid := (le_div_iff₀ (Nat.cast_pos.mpr s.sp)).mp
      (first.bound size cap s (Matching.empty_valid x))
    rw [Matching.empty_holes,card_univ] at paid
    exact partial_bound Fintype.card_pos lo many (paid.trans s.setup)

theorem light_finish (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (lp : 0 < L) (cap : ∀ v, freq Z x v ≤ min (L^2) Z.card)
    (route : Partial.Route x Z w (min (L^2) Z.card) L (tail (Fintype.card G) L)
      (Matching.empty I G) M) :
    ∃ a b z, Support.Finished M x a b z ∧ (z:ℝ) ≤ allowance (Fintype.card G) L := by
  obtain ⟨ok,eq⟩ := route.result size cap (Matching.empty_valid x)
  rw [ok.pending_holes size] at eq
  have mp : 0 < M.holes.card := by rw [eq]; exact lt_min Fintype.card_pos (by positivity)
  obtain ⟨a,b,z,solved⟩ := Support.finish size zero ok mp
  exact ⟨a,b,z,solved,Nat.cast_le.mpr (by rw [← eq]; exact solved.2.1)⟩

theorem run_exists (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (hi : Fintype.card G ≤ L^4) (big : Fintype.card G < 2^w) (lo : 16 ≤ w) :
    ∃ a b c cost done, Run x L w a b c cost done := by
  have lp : 0 < L := Nat.pos_of_ne_zero (by intro eq; simp [eq] at hi)
  rcases split x size Fintype.card_pos hi with ⟨Y,few,enough⟩|⟨Z,many,limit⟩
  · obtain ⟨P,d,c,cost,done,counts,rfl,inside,first,_,_,_,a,b,z,route,_⟩ :=
      Hierarchy.frequent_abelian size zero few enough big
    exact ⟨_,_,_,_,_,.frequent counts inside first route⟩
  have cap (v : G) : freq Z x v ≤ min (L^2) Z.card :=
    le_min (limit v) (card_filter_le _ _)
  have s := setting Fintype.card_pos lp big lo ((card_le_univ Z).trans size.le) many
  obtain ⟨c,cost,done,first,_,_,_,M,route,_⟩ :=
    Partial.partial_abelian size cap s (min_le_left _ _)
  obtain ⟨a,b,z,solved,_⟩ := light_finish size zero lp cap route
  exact ⟨_,_,_,_,_,.light many cap first route solved⟩

end ModularGame.Expected
