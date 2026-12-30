import ModularGame.Dynamic

/-!
# Repeating two-exchange batches

The dynamic alternative can refresh both pools at each stage. The
static alternative deletes spent indices and still has enough labels
for every later stage. Both support the same potential decrease and
the same bound on the number of successful batches.
-/
open Finset
noncomputable section
namespace ModularGame.Many
open Matching

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq I] [Fintype G]
  {M N : Matching I G} {x : I → G} {A B : Finset I}
  {p D w m n L u j : ℕ}

structure Static (M : Matching I G) (x : I → G) (A B : Finset I) (L w p D : ℕ) : Prop where
  pools : Pools M x A B
  left : M.holes.card ≤ A.card
  right : p+2*M.holes.card ≤ 2*B.card
  support : Fintype.card G ≤ D*L^2
  sparse : Sparse (B.image x) (Spread.threshold 2 p D w)

omit [DecidableEq I] in
theorem Static.broad (s : Static M x A B L w p D)
    (phase : Phase (Fintype.card G) L M.holes.card w) :
    Broad x A B (Fintype.card G) L M.holes.card w (Spread.threshold 2 p D w) := by
  have labA := card_image_iff.mpr s.pools.labelsA
  have labB := card_image_iff.mpr s.pools.labelsB
  have a : partners M.holes.card ≤ (A.image x).card :=
    (Nat.div_le_self _ _).trans (s.left.trans labA.ge)
  have b : partners M.holes.card ≤ (B.image x).card := by
    have := s.right
    unfold partners
    omega
  have lp := phase.lp
  have mp := phase.mp
  have cap : quota (Fintype.card G) M.holes.card L ≤ D := by
    apply (ceilDiv_le_iff_le_mul (by positivity : 0 < 64*M.holes.card*L)).mpr
    apply s.support.trans
    rw [sq,mul_comm D]
    have h : L ≤ 64*M.holes.card := phase.active.le.trans (by omega)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
  exact ⟨a,b,s.sparse,Spread.fits phase.wp (by decide)
    (phase.qp.trans_le cap) cap (by rw [sq]; exact phase.wide b b) (by have := s.right; omega)⟩

theorem Static.later (s : Static M x A B L w p D)
    (change : N.holes.card+j = M.holes.card)
    (left : A.card ≤ (A \ N.used).card+j) (right : B.card ≤ (B \ N.used).card+j) :
    Static N x (A \ N.used) (B \ N.used) L w p D := by
  exact ⟨s.pools.restrict,by have := s.left; omega,by have := s.right; omega,s.support,
    Spread.subset s.sparse (image_mono _ sdiff_subset)⟩

variable [Fintype I]

def Fuel (M : Matching I G) (x : I → G) (L w : ℕ) :=
  (Fintype.card I = Fintype.card G ∧ ∃ u, Refresh.Rich x M.holes.card L u) ∨
    ∃ A B p D, Static M x A B L w p D

def Visit (x : I → G) (L w : ℕ) (M N : Matching I G) (j z : ℕ) :=
  ∃ A B P c d, Refresh.Trades x M P c ∧ Trial x A B L w P N j d ∧ z = c+d

theorem one (fuel : Fuel M x L w) (ok : M.Valid x)
    (phase : Phase (Fintype.card G) L M.holes.card w) (big : Fintype.card G < 2^w) :
    ∃ N j z, Visit x L w M N j z ∧ N.Valid x ∧ N.holes.card+j = M.holes.card ∧
      j ≤ M.holes.card-L ∧ M.holes.card ≤ factor w*L*j ∧ z ≤ 76*Fintype.card G*w ∧
      Fuel N x L w := by
  rcases fuel with ⟨size,u,rich⟩ | ⟨A,B,p,D,s⟩
  · have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact phase.np)
    obtain ⟨P,A,B,c,Δ,refresh,valid,same,pools,broad,cost⟩ :=
      Refresh.pools rich ok size rfl phase big
    obtain ⟨N,j,d,run,next,delta,small,gain,price,_⟩ :=
      batch valid (L:=L) (by rwa [same]) big pools (Δ:=Δ) (by rwa [same])
    rw [same] at delta small gain
    refine ⟨N,j,c+d,⟨A,B,P,c,d,refresh,run,rfl⟩,next,delta,small,gain,?_,
      Or.inl ⟨size,u,rich.many,?_,rich.cap,rich.positive⟩⟩
    · linarith only [cost,price,Nat.le_mul_of_pos_right (Fintype.card G) phase.wp]
    · have h : N.holes.card ≤ M.holes.card := by omega
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add h (Nat.mul_le_mul_right _ h))).trans rich.room
  · have : Nonempty I := Fintype.card_pos_iff.mp
      ((phase.mp.trans_le s.left).trans_le (card_le_univ A))
    obtain ⟨N,j,d,run,next,delta,small,gain,price,left,right⟩ :=
      batch ok phase big s.pools (s.broad phase)
    exact ⟨N,j,0+d,⟨A,B,M,0,d,.nil _,run,rfl⟩,next,delta,small,gain,
      by rw [zero_add]; exact price.trans (by gcongr; decide),
      Or.inr ⟨_,_,p,D,s.later delta left right⟩⟩

inductive Rounds (x : I → G) (L w : ℕ) : Matching I G → Matching I G → ℕ → ℕ → Prop
  | done {M : Matching I G} (stop : M.holes.card = L) : Rounds x L w M M 0 0
  | step {M P N : Matching I G} {j k z c : ℕ} (trial : Visit x L w M P j z)
      (later : Rounds x L w P N k c) : Rounds x L w M N (1+k) (z+c)

theorem iterate {M : Matching I G} (ok : M.Valid x) (fuel : Fuel M x L w)
    (large : 128 ≤ L) (power : Fintype.card G ≤ L^4)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (lo : L ≤ M.holes.card) :
    ∃ N k z, Rounds x L w M N k z ∧ N.Valid x ∧ N.holes.card = L ∧
      (k:ℝ) ≤ Few.credit (factor w * L) M.holes.card ∧ z ≤ k*(76*Fintype.card G*w) := by
  by_cases stop : M.holes.card = L
  · exact ⟨_,0,0,.done stop,ok,stop,by simpa using Few.credit_nonneg (factor w*L) M.holes.card,Nat.zero_le _⟩
  have phase : Phase (Fintype.card G) L M.holes.card w :=
    ⟨large,by omega,card_le_univ _,power,wl⟩
  obtain ⟨P,j,c,run,valid,delta,small,gain,work,next⟩ := one fuel ok phase big
  have jp : 0 < j := Nat.pos_of_mul_pos_left (phase.mp.trans_le gain)
  obtain ⟨N,k,z,later,ready,eq,count,cost⟩ :=
    iterate valid next large power big wl (by omega)
  have step : 1 + Few.credit (factor w*L) P.holes.card ≤
      Few.credit (factor w*L) M.holes.card := by
    simpa only [Nat.cast_one] using Few.pay phase.mp delta
      (by rw [one_mul]; exact gain : 1*M.holes.card ≤ factor w*L*j)
  exact ⟨N,1+k,c+z,.step run later,ready,eq,
    by push_cast; exact (add_le_add le_rfl count).trans step,
    by rw [add_mul,one_mul]; exact Nat.add_le_add work cost⟩
termination_by M.holes.card
decreasing_by omega

theorem run (ok : M.Valid x) (fuel : Fuel M x L w)
    (large : 128 ≤ L) (power : Fintype.card G ≤ L^4)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (lo : L ≤ M.holes.card) :
    ∃ N k z, Rounds x L w M N k z ∧ N.Valid x ∧ N.holes.card = L ∧
      k ≤ 2^71*L*w^3 ∧ z ≤ 2^78*Fintype.card G*L*w^4 := by
  obtain ⟨N,k,z,run,valid,eq,count,work⟩ := iterate ok fuel large power big wl lo
  have h := count.trans (Few.credit_bound (by omega : 0 < w)
    ((card_le_univ M.holes).trans big.le) _)
  have num : k ≤ 2^71*L*w^3 := by
    have a : k ≤ 2*(factor w*L)*w := by exact_mod_cast h
    unfold factor at a
    linarith
  exact ⟨N,k,z,run,valid,eq,num,work.trans (by
    linarith only [Nat.mul_le_mul_right (76*Fintype.card G*w) num,
      Nat.zero_le (Fintype.card G*L*w^4)])⟩

end ModularGame.Many
