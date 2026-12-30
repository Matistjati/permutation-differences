import ModularGame.Support.Dense
import ModularGame.Support.Moment

/-!
# Successful dense walk outcomes

The continuation is evaluated on actual matchings produced by
the greedy order. Truncation leaves at least R holes.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Support
open Samples Scale Virtual

def factor (w : ℕ) := 2^63 * w^3

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] {M N : Matching I G} {x : I → G} {Z X : Finset I}
  {m w Q j d C r B R : ℕ} {h k : G} {E S T : Finset G} {p : G → Offer I G}

structure Progress (x : I → G) (m w : ℕ) (N : Matching I G) : Prop where
  ok : N.Valid x
  pos : 0 < N.holes.card
  less : N.holes.card < m
  gain : m ≤ factor w * (m-N.holes.card)

structure Reached (x : I → G) (m w Q R : ℕ) (N : Matching I G) : Prop where
  ok : N.Valid x
  floor : R ≤ N.holes.card
  le : N.holes.card ≤ m
  gain : sufficient (Fintype.card G) m Q (moment 256 w) (ratio 5 w) (m-R) (m-N.holes.card)

omit [DecidableEq I] in
theorem Reached.progress (b : Dense (Fintype.card G) m B w)
    (win : Reached x m w (Fintype.card G/m) 1 N) :
    Progress x m w N := by
  have large := b.gain win.gain
  have nonzero := Nat.pos_of_mul_pos_left (b.range.mp.trans_le large)
  exact ⟨win.ok,win.floor,by omega,large⟩

theorem reached {z : ℕ} (ok : M.Valid x) (le : R ≤ M.holes.card)
    (batch : Batch M N x h k X p E S T r j (M.holes.card-R) z)
    (amount : sufficient (Fintype.card G) M.holes.card Q
      (moment 256 w) (ratio 5 w) (M.holes.card-R) T.card) :
    Reached x M.holes.card w Q R N := by
  have lim := (card_le_card batch.run.sub).trans batch.cap
  have eq : N.holes.card + T.card = M.holes.card := by
    have le := batch.run.valid.card_used_le
    rw [batch.run.valid.card_holes,ok.card_holes,batch.run.count]
    rw [batch.run.count] at le
    omega
  exact ⟨batch.run.valid,by omega,by omega,by rw [show M.holes.card-N.holes.card=T.card by omega]; exact amount⟩

abbrev Order (M : Matching I G) (x : I → G) (h : G)
    (p : G → Offer I G) (E : Finset G) (k : G) :=
  Equiv.Perm ↥(Marks.remain E M.holes (markedHoles M x h p) k)

def Won (M N : Matching I G) (x : I → G) (X : Finset I) (w Q R : ℕ) (h : G)
    (p : G → Offer I G) (E : Finset G) (k : G) (π : Order M x h p E k) :=
  let V := Marks.remain E M.holes (markedHoles M x h p) k
  let D := Marks.graph E M.holes (markedHoles M x h p) (conflicts M p E) k
  ∃ A S T fee, After V D (firstSet V D π) A ∧ S ⊆ A ∧
    S.card = min (M.holes.card-R) A.card ∧
    Batch M N x h k X p E S T (ratio 5 w) (time w+1) (M.holes.card-R) fee ∧
    sufficient (Fintype.card G) M.holes.card Q
      (moment 256 w) (ratio 5 w) (M.holes.card-R) T.card

def chosen (M : Matching I G) (x : I → G) (X : Finset I) (w Q R : ℕ) (h : G)
    (p : G → Offer I G) (E : Finset G) (k : G) (π : Order M x h p E k) :=
  if proof : ∃ N, Won M N x X w Q R h p E k π then Classical.choose proof else M

theorem Won.reached {π : Order M x h p E k} (win : Won M N x X w Q R h p E k π)
    (ok : M.Valid x) (le : R ≤ M.holes.card) :
    Reached x M.holes.card w Q R N := by
  obtain ⟨_,_,_,_,_,_,_,batch,amount⟩ := win
  exact Support.reached ok le batch amount

def clean (M : Matching I G) (x : I → G) (w : ℕ) (h : G)
    (p : G → Offer I G) (E : Finset G) (k : G) (π : Order M x h p E k) :=
  CleanOrder E M.holes (markedHoles M x h p) (conflicts M p E) (ratio 5 w) k π

variable [Nonempty I] {σ : Equiv.Perm G} {z : Experiment M x X Q (time w)}

theorem win (ok : M.Valid x) (mp : 0 < M.holes.card) (le : R ≤ M.holes.card)
    (a : Candidates M x X Q (time w) (moment 256 w) d σ h z p)
    (k : G) (π : Order M x h p (surviving σ (values x X) h z) k)
    (good : clean M x w h p (surviving σ (values x X) h z) k π) :
    Reached x M.holes.card w Q R (chosen M x X w Q R h p (surviving σ (values x X) h z) k π) := by
  let E := surviving σ (values x X) h z
  have won : ∃ N, Won M N x X w Q R h p E k π := by
    obtain ⟨⟨A,run⟩,execute⟩ := a.ordered ok mp (ratio 5 w) k π good
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (min_le_right (M.holes.card-R) A.card)
    obtain ⟨T,N,fee,batch,amount⟩ := execute A run _ S sub card
    exact ⟨N,A,S,T,fee,run,sub,card,batch,amount⟩
  rw [chosen,dite_eq_left won]
  exact (Classical.choose_spec won).reached ok le

def ordered (M : Matching I G) (x : I → G) (X : Finset I) (w Q R : ℕ) (h : G)
    (p : G → Offer I G) (E : Finset G) (k : G) (u : Matching I G → ℝ) :=
  avg fun π : Order M x h p E k =>
    if clean M x w h p E k π then u (chosen M x X w Q R h p E k π) else 0

theorem ordered_moment (ok : M.Valid x) (mp : 0 < M.holes.card) (le : R ≤ M.holes.card)
    (a : Candidates M x X Q (time w) (moment 256 w) d σ h z p) (k : G) :
    let E := surviving σ (values x X) h z
    Moment (Reached x M.holes.card w Q R)
      (orderRate E M.holes (markedHoles M x h p) (conflicts M p E) (ratio 5 w) k)
      (ordered M x X w Q R h p E k) := by
  intro E
  let pred := clean M x w h p E k
  have step (π : Order M x h p E k) : Moment (Reached x M.holes.card w Q R)
      (flag (pred π))
      (fun u => if pred π then u (chosen M x X w Q R h p E k π) else 0) := by
    exact Moment.event _ (win ok mp le a k π)
  exact Moment.avg (p:=fun π => flag (pred π))
    (eval:=fun π u => if pred π then u (chosen M x X w Q R h p E k π) else 0) step

end ModularGame.Support
