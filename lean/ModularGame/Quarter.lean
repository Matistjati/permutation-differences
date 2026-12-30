import ModularGame.StaticPools

/-!
# Fourth-root construction traces for every zero-sum input

The two counters are the number of successful batches and the sum of
the recorded prefix, preparation, exchange and final insertion charges.
They are bounds on mathematical traces. They do not include a cost for
finding a flow, computing a packing, or identifying a cheap branch of
the finite decision trees.
-/
open Finset
noncomputable section
namespace ModularGame
open Retire

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w L u b n : ℕ}

inductive Quarter (x : I → G) (L w : ℕ) (a b : I ≃ G) : ℕ → ℕ → Prop
  | few {k c : ℕ}
      (run : Few.Run x L (Fintype.card G ⌈/⌉ (L^2)) w a b k c) :
      Quarter x L w a b k c
  | many {A : Finset I} {D : Finset G} {V : ℕ} {p : Fin V → G}
      {M N : Matching (I ⊕ Fin V) G} {i k z t c : ℕ}
      (start : Many.Start x A D p L (Many.initial L) w)
      (first : Block.Realized (augmented x p) (original V A)ᶜ L 2 w M i)
      (pref : Prefix x p A M)
      (rounds : Many.Rounds (augmented x p) L w M N k z)
      (valid : N.Valid (augmented x p)) (last : N.holes.card = L)
      (endgame : Finish x p N a b t c) :
      Quarter x L w a b k (i+z+t+c)

namespace Many

theorem charges {V k i z t c : ℕ} (s : Setup n L u b) (wp : 0 < w)
    (copies : V ≤ 7*b) (pre : i ≤ 34000*n*L*w^13) (rounds : k ≤ 2^71*L*w^3)
    (batch : z ≤ 2^78*n*L*w^4) (trade : t*L ≤ 2*(n*(3*V+2*L^2))*w)
    (last : c ≤ 2*L*n) : k ≤ 2^115*L*w^11 ∧ i+z+t+c ≤ 2^122*n*L*w^13 := by
  have v : V ≤ L^2 := by have := s.small; have := s.scale.upper; omega
  have pay : t ≤ 10*n*L*w := by
    apply Nat.le_of_mul_le_mul_right _ s.scale.lp
    linarith only [trade,Nat.mul_le_mul_right (n*w) v]
  have low := Nat.le_mul_of_pos_right (n*L) wp
  have high := Nat.mul_le_mul_left (n*L) (Nat.le_self_pow (by decide : 13 ≠ 0) w)
  have mid := Nat.mul_le_mul_left (n*L) (Nat.pow_le_pow_right wp (by decide : 4 ≤ 13))
  refine ⟨rounds.trans ?_,?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
      (Nat.pow_le_pow_right wp (by decide))
  · linarith only [pre,batch,pay,last,low,high,mid,Nat.zero_le (n*L*w^13)]

theorem solution (s : Setup (Fintype.card G) L u (initial L))
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (many : u ≤ (univ.image x).card) (big : Fintype.card G < 2^w) (wl : 16 ≤ w) :
    ∃ (a b : I ≃ G) (k c : ℕ), Quarter x L w a b k c ∧ (∀ j, x j = a j + b j) ∧
      k ≤ 2^115*L*w^11 ∧ c ≤ 2^122*Fintype.card G*L*w^13 := by
  have wp : 0 < w := by omega
  obtain ⟨A,D,V,p,plan⟩ := start s size many big
  obtain ⟨M,i,pref,eq,fuel,first,work⟩ := plan.realize s size many big wl
  obtain ⟨N,k,z,rounds,valid,last,count,batch⟩ :=
    run pref.1 fuel s.normal s.power big wl (by rw [eq]; exact s.width)
  obtain ⟨a,b,t,c,endgame,sol,swap,tail⟩ :=
    Retire.finish size zero big wp s.scale.lp plan.padded valid last.ge (by omega)
  exact ⟨a,b,k,_,.many plan first pref rounds valid last endgame,sol,
    charges s wp plan.copies (work.trans (s.cost big wp)) count batch swap tail⟩

end Many

theorem quarter_abelian (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (lo : (L-1)^4 < Fintype.card G)
    (hi : Fintype.card G ≤ L^4) (big : Fintype.card G < 2^w) (wl : 16 ≤ w) :
    ∃ (a b : I ≃ G) (k c : ℕ), Quarter x L w a b k c ∧ (∀ j, x j = a j + b j) ∧
      k ≤ 2^115*L*w^11 ∧ c ≤ 2^122*Fintype.card G*L*w^13 := by
  have few (run : Few.Solution x L (Fintype.card G ⌈/⌉ (L^2)) w) :
      ∃ (a b : I ≃ G) (k c : ℕ), Quarter x L w a b k c ∧ (∀ j, x j = a j + b j) ∧
        k ≤ 2^115*L*w^11 ∧ c ≤ 2^122*Fintype.card G*L*w^13 := by
    obtain ⟨a,b,k,c,path,sol,cost⟩ := run
    exact ⟨a,b,k,c,.few path,sol,cost⟩
  rcases le_total L (2^20) with small | large
  · have lp : 0 < L := Nat.pos_of_ne_zero (by intro eq; simp [eq] at hi)
    exact few (Few.fallback size zero lp (by omega) (Many.small_order small hi wl))
  rcases le_total (univ.image x).card (Fintype.card G ⌈/⌉ (L^2)) with narrow | broad
  · exact few (Few.few_bound size zero lo hi big wl narrow)
  exact Many.solution (Many.setup large lo hi) size zero broad big wl

theorem quarter_cyclic {n : ℕ} [NeZero n] {x : Fin n → ZMod n}
    (zero : ∑ i, x i = 0) (lo : (L-1)^4 < n)
    (hi : n ≤ L^4) (big : n < 2^w) (wl : 16 ≤ w) :
    ∃ (a b : Fin n ≃ ZMod n) (k c : ℕ), Quarter x L w a b k c ∧ (∀ j, x j = a j + b j) ∧
      k ≤ 2^115*L*w^11 ∧ c ≤ 2^122*n*L*w^13 := by
  simpa only [ZMod.card] using quarter_abelian
    (by rw [Fintype.card_fin,ZMod.card]) zero (L:=L) (w:=w)
    (by rwa [ZMod.card]) (by rwa [ZMod.card]) (by rwa [ZMod.card]) wl

end ModularGame
