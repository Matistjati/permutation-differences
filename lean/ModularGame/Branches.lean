import ModularGame.Errors

/-!
# One preparation with explicitly chosen parameters

The subset V is fixed before the random flips. For d ≤ Q its
differences generate the balls used by the network. For d > Q it
is a Q-element subset of labels for direct insertions.
-/
open Finset
noncomputable section
namespace ModularGame.Few
open Mixing

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {D : Finset G} {M : Matching I G} {x : I → G} {S : Finset I}
  {L u m w : ℕ}

def needed (d Q L m w : ℕ) :=
  if d ≤ Q then cap L m * copies Q d * w^10 else 1

def Reserve (x : I → G) (D : Finset G) (S : Finset I) (L u m w : ℕ) :=
  ∀ d ∈ D, needed D.card (scale L u m) L m w ≤ (S.filter (fun i => x i = d)).card

def Moves (D V : Finset G) (L u m w : ℕ) :=
  V ⊆ D ∧ if D.card ≤ scale L u m then V.card ≤ 4*w+1 else V.card = scale L u m

def Prepared (N : Matching I G) (x : I → G) (D V : Finset G)
    (S : Finset I) (L u m w : ℕ) :=
  let Q := scale L u m
  let R := copies Q D.card
  if D.card ≤ Q then
    Append.Prepared N x D V S R (terminal w) (gate R w) (rate w) (cap L m)
  else
    Direct.Advance N x V S (peak w) (rate w) (cap L m)

open scoped Classical in
def failure (x : I → G) (D V : Finset G) (S : Finset I)
    (L u m w : ℕ) (N : Matching I G) : ℝ :=
  if Prepared N x D V S L u m w then 0 else 1

omit [AddCommGroup G] [Fintype G] [DecidableEq I] in
theorem Reserve.direct (room : Reserve x D S L u m w) (many : ¬ D.card ≤ scale L u m) :
    Direct.Supplied x D S := by
  intro d hd
  have le := room d hd
  rw [needed,ite_eq_right many] at le
  obtain ⟨i,hi⟩ := card_pos.mp le
  exact ⟨i,mem_filter.mp hi⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq I] in
theorem Reserve.walk (room : Reserve x D S L u m w) (small : D.card ≤ scale L u m)
    (rp : 0 < copies (scale L u m) D.card) (wl : 16 ≤ w) :
    ∀ d ∈ D, cap L m * (4*gate (copies (scale L u m) D.card) w+1)
      ≤ (S.filter (fun i => x i = d)).card := by
  intro d hd
  apply le_trans _ (room d hd)
  rw [needed,ite_eq_left small,mul_assoc]
  exact Nat.mul_le_mul_left _ (gate_cost rp wl)

/-- With the parameters fixed, preparation succeeds with probability
at least one half in both branches of the construction. -/
theorem branches [Nonempty I] (ok : M.Valid x)
    (s : Stage (Fintype.card G) L u M.holes.card)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w)
    (large : L ≤ D.card) (reach : u ≤ (Flow.reach D).card)
    (dis : Disjoint M.used S) (room : Reserve x D S L u M.holes.card w) :
    ∃ V, Moves D V L u M.holes.card w ∧
      forecast x (failure x D V S L u M.holes.card w) (steps M.holes.card w) M ≤ 1/2 := by
  classical
  let n := Fintype.card G
  let m := M.holes.card
  let Q := scale L u m
  let R := copies Q D.card
  have wp : 0 < w := by omega
  have hm : m < 2^w := (card_le_univ M.holes).trans_lt big
  have fourier := spectral_cap s.mp wp hm
  by_cases small : D.card ≤ Q
  · obtain ⟨g,hg⟩ := card_pos.mp (s.lp.trans_le large)
    obtain ⟨rp,_,size⟩ := s.room large small
    have ratio : (R:ℝ)*D.card ≤ 2*(Q:ℝ) := by exact_mod_cast size
    have hp : (0:ℝ) < terminal w := by unfold terminal; positivity
    obtain ⟨V,sub,_,sz,prepare⟩ := Append.prepared_tail (I:=I)
      (A:=spectral m w) (K:=overlap n m D.card w) hg big small (s.q_le.trans reach) rp
      ratio (peak_room wp) (terminal_room w) (gate_room rp wp) (rate_pos wp)
      (margin_nn m w) hp
    have tail := prepare x M S (cap L m) (steps m w) ok s.two dis (room.walk small rp wl)
      fourier (s.append_rate wp large size)
    refine ⟨V,⟨sub,ite_eq_left small ▸ sz⟩,?_⟩
    have eq (N : Matching I G) : failure x D V S L u m w N =
        Append.unsuccessful N x D V S R (terminal w) (gate R w) (rate w) (cap L m) := by
      simp only [failure,Prepared,Append.unsuccessful,show D.card ≤ scale L u m from small,
        ite_true,R,Q]
    rw [funext eq]
    exact tail.trans (total_error s.np s.mp wl s.scale_small s.qp small big)
  · obtain ⟨V,sub,sz,prepare⟩ := Direct.subset_tail (I:=I)
      (A:=spectral m w) (r:=rate w) (a:=margin m w) s.qp (le_of_not_ge small)
    have tail := prepare x M S (peak w) (cap L m) (steps m w) ok s.two dis
      (room.direct small) (rate_pos wp) (margin_nn m w) fourier (s.direct_rate wp)
    refine ⟨V,⟨sub,ite_eq_right small ▸ sz⟩,?_⟩
    have eq (N : Matching I G) : failure x D V S L u m w N =
        Direct.failure N x V S (peak w) (rate w) (cap L m) := by
      simp only [failure,Prepared,Direct.failure,show ¬ D.card ≤ scale L u m from small,ite_false]
    rw [funext eq]
    exact tail.trans (direct_error s.np s.mp wl s.scale_small s.qp big)

end ModularGame.Few
