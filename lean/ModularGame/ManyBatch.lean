import ModularGame.Partners
import ModularGame.WalkTransfer

/-!
# A two-exchange batch

The current records after collection give either many free placements
or many packed walks. Clip the selected set to leave at least L holes.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq I] [Fintype G]
  {M N : Matching I G} {x : I → G} {A B : Finset I}
  {U H : Finset G} {S : State I G} {w m L Δ : ℕ}

structure Broad (x : I → G) (A B : Finset I) (n L m w Δ : ℕ) : Prop where
  left : partners m ≤ (A.image x).card
  right : partners m ≤ (B.image x).card
  sparse : Sparse (B.image x) Δ
  low : quota n m L * Δ ≤ budget w * (B.image x).card^2

omit [DecidableEq I] [DecidableEq G] [AddCommGroup G] [Fintype G] in
theorem Pools.move (pools : Pools M x A B) (eq : N.used = M.used) : Pools N x A B :=
  ⟨pools.separate,by rw [eq]; exact pools.left,by rw [eq]; exact pools.right,
    pools.labelsA,pools.labelsB⟩

theorem progress [Nonempty I] (phase : Phase (Fintype.card G) L m w)
    (ready : S.Ready x U m) (pools : Pools S.current x A B)
    (broad : Broad x A B (Fintype.card G) L m w Δ)
    (flat : Prune.Flat H (Few.spectral m w)) (eq : H.card = m)
    (sub : U ⊆ H) (size : U.card = partners m) (count : S.held.card = rows m)
    (good : S.Quality x (A.image x) (B.image x) (rows m) Δ) :
    ∃ N j c, Transfer S.current N x A B j c ∧ c ≤ Fintype.card G ∧
      j ≤ m-L ∧ m ≤ factor w * L * j := by
  have lu : rows m ≤ partners m := by unfold rows partners; omega
  have lx := lu.trans broad.left
  have ly := lu.trans broad.right
  rcases good.cases count with many | many
  · have within : S.release x (A.image x) ⊆ S.held ×ˢ A.image x :=
      (filter_subset _ _).trans (filter_subset _ _)
    obtain ⟨W,subW,starts,labels,ends,gain⟩ :=
      immediate within (by rwa [count]) (phase.kp.trans_le lx) many
    obtain ⟨V,inside,sz⟩ := exists_subset_card_eq (min_le_right (m-L) W.card)
    obtain ⟨N,install⟩ := free_transfer ready pools (inside.trans subW) (starts.mono inside)
      (labels.mono inside) (ends.mono inside)
    exact ⟨N,V.card,0,install,Nat.zero_le _,sz.le.trans (min_le_left _ _),
      by rw [sz]; exact phase.clip (phase.simple gain)⟩
  have rateOK : 0 < rate w := by have := phase.wp; unfold rate; positivity
  obtain ⟨h,W,subW,inj,ends,clear,gain⟩ :=
    occupied good count many phase.kp lx ly phase.qp (phase.wide broad.left broad.right)
      broad.low phase.limit (by rw [size]; exact phase.up) sub flat rateOK
      (by rw [eq,size]; exact phase.packing)
  rw [size] at gain
  obtain ⟨V,inside,sz⟩ := exists_subset_card_eq (min_le_right (m-L) W.card)
  obtain ⟨N,c,install,work⟩ := walk_transfer ready pools (inside.trans subW)
    (fun i => (inj i).mono inside) (ends.mono inside) (fun j hj => clear j (inside hj))
  exact ⟨N,V.card,c,install,work,sz.le.trans (min_le_left _ _),
    by rw [sz]; exact phase.clip (phase.gain gain)⟩

def Trial (x : I → G) (A B : Finset I) (L w : ℕ)
    (M N : Matching I G) (j z : ℕ) :=
  let n := Fintype.card G
  let m := M.holes.card
  ∃ (Δ : ℕ) (R : Matching I G) (U : Finset G) (S : State I G) (d c : ℕ),
    Pools M x A B ∧ Broad x A B n L m w Δ ∧
    Few.Flips x M (Few.steps m w) R d ∧ Prune.Flat R.holes (Few.spectral m w) ∧
    U ⊆ R.holes ∧ U.card = partners m ∧
    State.History x U (State.init R) (rows m) S ∧
    State.forecast x U (State.failed x (A.image x) (B.image x) (rows m) Δ)
      (rows m) (State.init R) ≤ 1/2 ∧
    S.Quality x (A.image x) (B.image x) (rows m) Δ ∧
    Transfer S.current N x A B j c ∧ z = d + S.work + c

theorem batch [Nonempty I] (ok : M.Valid x) (phase : Phase (Fintype.card G) L M.holes.card w)
    (big : Fintype.card G < 2^w) (pools : Pools M x A B)
    (broad : Broad x A B (Fintype.card G) L M.holes.card w Δ) :
    ∃ N j z, Trial x A B L w M N j z ∧ N.Valid x ∧ N.holes.card+j = M.holes.card ∧
      j ≤ M.holes.card-L ∧ M.holes.card ≤ factor w*L*j ∧ z ≤ 66*Fintype.card G*w ∧
      A.card ≤ (A \ N.used).card+j ∧ B.card ≤ (B \ N.used).card+j := by
  obtain ⟨R,d,flips,flat,work⟩ := flatten ok phase.mp big phase.bits
  obtain ⟨valid,keep⟩ := flips.valid ok
  have eq : R.holes.card = M.holes.card := by rw [valid.card_holes,keep,ok.card_holes]
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq
    (by rw [eq]; unfold partners; omega : partners M.holes.card ≤ R.holes.card)
  have protect : 4*U.card ≤ R.holes.card := by rw [eq,sz]; unfold partners; omega
  have small : 40*rows M.holes.card ≤ R.holes.card := by rw [eq]; unfold rows; omega
  have xp := phase.up.trans_le broad.left
  have yp := phase.up.trans_le broad.right
  obtain ⟨S,hist,ready,count,same,good⟩ :=
    State.collect valid sub protect xp yp phase.kp small broad.sparse
  have next := pools.move (same.trans keep)
  rw [eq] at ready
  obtain ⟨N,j,c,run,price,le,gain⟩ :=
    progress phase ready next broad flat eq sub sz count good
  refine ⟨N,j,d+S.work+c,⟨Δ,R,U,S,d,c,pools,broad,flips,flat,sub,sz,hist,
    State.probability valid sub protect xp yp phase.kp small broad.sparse,good,run,rfl⟩,
    run.valid,?_,le,gain,?_,run.loss next⟩
  · rw [run.valid.card_holes,run.size,same,keep,ok.card_holes]
    rw [ok.card_holes] at le
    omega
  · have bound := Nat.le_mul_of_pos_right (Fintype.card G) phase.wp
    linarith only [bound,work,price,good.2.2]

end ModularGame.Many
